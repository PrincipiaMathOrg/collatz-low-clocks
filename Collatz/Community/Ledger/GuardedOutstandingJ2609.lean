set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2609.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2609, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2609 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2609.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2609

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










/-- Cell 0 at j = 2609: u = 0 + 2609*2 = 5218, B = 3005650, arrivals 77/139. -/
theorem cell0_arrivals :
    iter 77 3005650 = 1 ∧ iter 139 27050849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3005650 ↔ P 27050849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 138, value 2. -/
theorem cell0_meet : iter 138 3005650 = iter 138 27050849 := by
  decide +kernel
/-- Cell 1 at j = 2609: u = 1 + 2609*4 = 10437, B = 6011794, arrivals 110/205. -/
theorem cell1_arrivals :
    iter 110 6011794 = 1 ∧ iter 205 54106145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6011794 ↔ P 54106145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6011794 ≠ iter k 54106145 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2609: u = 7 + 2609*8 = 20879, B = 12026386, arrivals 111/149. -/
theorem cell2_arrivals :
    iter 111 12026386 = 1 ∧ iter 149 108237473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12026386 ↔ P 108237473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 148, value 2. -/
theorem cell2_meet : iter 148 12026386 = iter 148 108237473 := by
  decide +kernel
/-- Cell 3 at j = 2609: u = 11 + 2609*16 = 41755, B = 24050962, arrivals 169/180. -/
theorem cell3_arrivals :
    iter 169 24050962 = 1 ∧ iter 180 216458657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24050962 ↔ P 216458657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24050962 ≠ iter k 216458657 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2609: u = 19 + 2609*32 = 83507, B = 48100114, arrivals 208/208. -/
theorem cell4_arrivals :
    iter 208 48100114 = 1 ∧ iter 208 432901025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48100114 ↔ P 432901025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 31, value 2892530. -/
theorem cell4_meet : iter 31 48100114 = iter 31 432901025 := by
  decide +kernel
/-- Cell 5 at j = 2609: u = 3 + 2609*64 = 166979, B = 96179986, arrivals 190/179. -/
theorem cell5_arrivals :
    iter 190 96179986 = 1 ∧ iter 179 865619873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96179986 ↔ P 865619873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 96179986 ≠ iter k 865619873 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2609: u = 99 + 2609*128 = 334051, B = 192413458, arrivals 191/83. -/
theorem cell6_arrivals :
    iter 191 192413458 = 1 ∧ iter 83 1731721121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192413458 ↔ P 1731721121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 190, value 2. -/
theorem cell6_meet : iter 190 192413458 = iter 190 1731721121 := by
  decide +kernel
/-- Cell 7 at j = 2609: u = 35 + 2609*256 = 667939, B = 384732946, arrivals 173/173. -/
theorem cell7_arrivals :
    iter 173 384732946 = 1 ∧ iter 173 3462596513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384732946 ↔ P 3462596513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 57775106. -/
theorem cell7_meet : iter 17 384732946 = iter 17 3462596513 := by
  decide +kernel
/-- Cell 8 at j = 2609: u = 419 + 2609*512 = 1336227, B = 769666834, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 769666834 = 1 ∧ iter 117 6927001505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 769666834 ↔ P 6927001505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 65013968. -/
theorem cell8_meet : iter 21 769666834 = iter 21 6927001505 := by
  decide +kernel
/-- Cell 9 at j = 2609: u = 675 + 2609*1024 = 2672291, B = 1539239698, arrivals 186/186. -/
theorem cell9_arrivals :
    iter 186 1539239698 = 1 ∧ iter 186 13853157281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1539239698 ↔ P 13853157281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 65009999. -/
theorem cell9_meet : iter 22 1539239698 = iter 22 13853157281 := by
  decide +kernel
/-- Cell 10 at j = 2609: u = 163 + 2609*2048 = 5343395, B = 3077795602, arrivals 103/149. -/
theorem cell10_arrivals :
    iter 103 3077795602 = 1 ∧ iter 149 27700160417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3077795602 ↔ P 27700160417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 148, value 2. -/
theorem cell10_meet : iter 148 3077795602 = iter 148 27700160417 := by
  decide +kernel
/-- Cell 11 at j = 2609: u = 1187 + 2609*4096 = 10687651, B = 6156087058, arrivals 204/88. -/
theorem cell11_arrivals :
    iter 204 6156087058 = 1 ∧ iter 88 55404783521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6156087058 ↔ P 55404783521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 203, value 2. -/
theorem cell11_meet : iter 203 6156087058 = iter 203 55404783521 := by
  decide +kernel
/-- Cell 12 at j = 2609: u = 7331 + 2609*8192 = 21380259, B = 12315029266, arrivals 121/121. -/
theorem cell12_arrivals :
    iter 121 12315029266 = 1 ∧ iter 121 110835263393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12315029266 ↔ P 110835263393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 60, value 27155. -/
theorem cell12_meet : iter 60 12315029266 = iter 60 110835263393 := by
  decide +kernel
/-- Cell 13 at j = 2609: u = 3235 + 2609*16384 = 42749091, B = 24623476498, arrivals 225/225. -/
theorem cell13_arrivals :
    iter 225 24623476498 = 1 ∧ iter 225 221611288481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24623476498 ↔ P 221611288481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 85, value 208937. -/
theorem cell13_meet : iter 85 24623476498 = iter 85 221611288481 := by
  decide +kernel
/-- Cell 14 at j = 2609: u = 11427 + 2609*32768 = 85503139, B = 49249808146, arrivals 264/207. -/
theorem cell14_arrivals :
    iter 264 49249808146 = 1 ∧ iter 207 443248273313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49249808146 ↔ P 443248273313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 49249808146 ≠ iter k 443248273313 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2609: u = 27811 + 2609*131072 = 341994659, B = 196988923666, arrivals 155/155. -/
theorem cell16_arrivals :
    iter 155 196988923666 = 1 ∧ iter 155 1772900312993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196988923666 ↔ P 1772900312993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 70, value 34355. -/
theorem cell16_meet : iter 70 196988923666 = iter 70 1772900312993 := by
  decide +kernel
/-- Cell 17 at j = 2609: u = 224419 + 2609*262144 = 684158115, B = 394075074322, arrivals 164/183. -/
theorem cell17_arrivals :
    iter 164 394075074322 = 1 ∧ iter 183 3546675668897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394075074322 ↔ P 3546675668897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 394075074322 ≠ iter k 3546675668897 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2609: u = 93347 + 2609*524288 = 1367960739, B = 787945385746, arrivals 203/165. -/
theorem cell18_arrivals :
    iter 203 787945385746 = 1 ∧ iter 165 7091508471713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 787945385746 ↔ P 7091508471713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 202, value 2. -/
theorem cell18_meet : iter 202 787945385746 = iter 202 7091508471713 := by
  decide +kernel
/-- Cell 28 at j = 2609: u = 409824419 + 2609*452984832 = 1182247251107, B = 680974416637714, arrivals 273/273. -/
theorem cell28_arrivals :
    iter 273 680974416637714 = 1 ∧ iter 273 6128769749739425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 680974416637714 ↔ P 6128769749739425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 159964014827. -/
theorem cell28_meet : iter 39 680974416637714 = iter 39 6128769749739425 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2609: [1, 3, 5, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6011794 ≠ iter k 54106145 ∧
    iter k 24050962 ≠ iter k 216458657 ∧
    iter k 96179986 ≠ iter k 865619873 ∧
    iter k 49249808146 ≠ iter k 443248273313 ∧
    iter k 394075074322 ≠ iter k 3546675668897 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2609
