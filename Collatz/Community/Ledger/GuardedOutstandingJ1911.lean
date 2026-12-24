set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1911.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1911, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1911 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1911.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1911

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










/-- Cell 0 at j = 1911: u = 0 + 1911*2 = 3822, B = 2201554, arrivals 99/99. -/
theorem cell0_arrivals :
    iter 99 2201554 = 1 ∧ iter 99 19813985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2201554 ↔ P 19813985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 39, value 4655. -/
theorem cell0_meet : iter 39 2201554 = iter 39 19813985 := by
  decide +kernel
/-- Cell 1 at j = 1911: u = 1 + 1911*4 = 7645, B = 4403602, arrivals 62/184. -/
theorem cell1_arrivals :
    iter 62 4403602 = 1 ∧ iter 184 39632417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4403602 ↔ P 39632417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 183, value 2. -/
theorem cell1_meet : iter 183 4403602 = iter 183 39632417 := by
  decide +kernel
/-- Cell 2 at j = 1911: u = 7 + 1911*8 = 15295, B = 8810002, arrivals 185/112. -/
theorem cell2_arrivals :
    iter 185 8810002 = 1 ∧ iter 112 79290017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8810002 ↔ P 79290017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8810002 ≠ iter k 79290017 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1911: u = 11 + 1911*16 = 30587, B = 17618194, arrivals 224/224. -/
theorem cell3_arrivals :
    iter 224 17618194 = 1 ∧ iter 224 158563745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17618194 ↔ P 158563745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 88, value 40871. -/
theorem cell3_meet : iter 88 17618194 = iter 88 158563745 := by
  decide +kernel
/-- Cell 4 at j = 1911: u = 19 + 1911*32 = 61171, B = 35234578, arrivals 130/103. -/
theorem cell4_arrivals :
    iter 130 35234578 = 1 ∧ iter 103 317111201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35234578 ↔ P 317111201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35234578 ≠ iter k 317111201 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1911: u = 3 + 1911*64 = 122307, B = 70448914, arrivals 134/104. -/
theorem cell5_arrivals :
    iter 134 70448914 = 1 ∧ iter 104 634040225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70448914 ↔ P 634040225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 133, value 2. -/
theorem cell5_meet : iter 133 70448914 = iter 133 634040225 := by
  decide +kernel
/-- Cell 6 at j = 1911: u = 99 + 1911*128 = 244707, B = 140951314, arrivals 116/116. -/
theorem cell6_arrivals :
    iter 116 140951314 = 1 ∧ iter 116 1268561825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140951314 ↔ P 1268561825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 33904757. -/
theorem cell6_meet : iter 29 140951314 = iter 29 1268561825 := by
  decide +kernel
/-- Cell 7 at j = 1911: u = 35 + 1911*256 = 489251, B = 281808658, arrivals 247/163. -/
theorem cell7_arrivals :
    iter 247 281808658 = 1 ∧ iter 163 2536277921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281808658 ↔ P 2536277921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 246, value 2. -/
theorem cell7_meet : iter 246 281808658 = iter 246 2536277921 := by
  decide +kernel
/-- Cell 8 at j = 1911: u = 419 + 1911*512 = 978851, B = 563818258, arrivals 145/145. -/
theorem cell8_arrivals :
    iter 145 563818258 = 1 ∧ iter 145 5074364321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563818258 ↔ P 5074364321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 11906471. -/
theorem cell8_meet : iter 23 563818258 = iter 23 5074364321 := by
  decide +kernel
/-- Cell 9 at j = 1911: u = 675 + 1911*1024 = 1957539, B = 1127542546, arrivals 165/135. -/
theorem cell9_arrivals :
    iter 165 1127542546 = 1 ∧ iter 135 10147882913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1127542546 ↔ P 10147882913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 164, value 2. -/
theorem cell9_meet : iter 164 1127542546 = iter 164 10147882913 := by
  decide +kernel
/-- Cell 10 at j = 1911: u = 163 + 1911*2048 = 3913891, B = 2254401298, arrivals 212/212. -/
theorem cell10_arrivals :
    iter 212 2254401298 = 1 ∧ iter 212 20289611681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2254401298 ↔ P 20289611681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 95, value 13619. -/
theorem cell10_meet : iter 95 2254401298 = iter 95 20289611681 := by
  decide +kernel
/-- Cell 11 at j = 1911: u = 1187 + 1911*4096 = 7828643, B = 4509298450, arrivals 232/232. -/
theorem cell11_arrivals :
    iter 232 4509298450 = 1 ∧ iter 232 40583686049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4509298450 ↔ P 40583686049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 60259835. -/
theorem cell11_meet : iter 30 4509298450 = iter 30 40583686049 := by
  decide +kernel
/-- Cell 12 at j = 1911: u = 7331 + 1911*8192 = 15662243, B = 9021452050, arrivals 195/195. -/
theorem cell12_arrivals :
    iter 195 9021452050 = 1 ∧ iter 195 81193068449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9021452050 ↔ P 81193068449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 177, value 101. -/
theorem cell12_meet : iter 177 9021452050 = iter 177 81193068449 := by
  decide +kernel
/-- Cell 13 at j = 1911: u = 3235 + 1911*16384 = 31313059, B = 18036322066, arrivals 196/223. -/
theorem cell13_arrivals :
    iter 196 18036322066 = 1 ∧ iter 223 162326898593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18036322066 ↔ P 162326898593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18036322066 ≠ iter k 162326898593 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1911: u = 11427 + 1911*32768 = 62631075, B = 36075499282, arrivals 113/197. -/
theorem cell14_arrivals :
    iter 113 36075499282 = 1 ∧ iter 197 324679493537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36075499282 ↔ P 324679493537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 196, value 2. -/
theorem cell14_meet : iter 196 36075499282 = iter 196 324679493537 := by
  decide +kernel
/-- Cell 16 at j = 1911: u = 27811 + 1911*131072 = 250506403, B = 144291688210, arrivals 226/226. -/
theorem cell16_arrivals :
    iter 226 144291688210 = 1 ∧ iter 226 1298625193889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144291688210 ↔ P 1298625193889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 102, value 1654742. -/
theorem cell16_meet : iter 102 144291688210 = iter 102 1298625193889 := by
  decide +kernel
/-- Cell 17 at j = 1911: u = 224419 + 1911*262144 = 501181603, B = 288680603410, arrivals 162/257. -/
theorem cell17_arrivals :
    iter 162 288680603410 = 1 ∧ iter 257 2598125430689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288680603410 ↔ P 2598125430689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 288680603410 ≠ iter k 2598125430689 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1911: u = 93347 + 1911*524288 = 1002007715, B = 577156443922, arrivals 201/201. -/
theorem cell18_arrivals :
    iter 201 577156443922 = 1 ∧ iter 201 5194407995297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577156443922 ↔ P 5194407995297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 59, value 7634801. -/
theorem cell18_meet : iter 59 577156443922 = iter 59 5194407995297 := by
  decide +kernel
/-- Cell 28 at j = 1911: u = 409824419 + 1911*452984832 = 866063838371, B = 498852770901778, arrivals 168/168. -/
theorem cell28_arrivals :
    iter 168 498852770901778 = 1 ∧ iter 168 4489674938116001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498852770901778 ↔ P 4489674938116001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 144, value 692. -/
theorem cell28_meet : iter 144 498852770901778 = iter 144 4489674938116001 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1911: [2, 4, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8810002 ≠ iter k 79290017 ∧
    iter k 35234578 ≠ iter k 317111201 ∧
    iter k 18036322066 ≠ iter k 162326898593 ∧
    iter k 288680603410 ≠ iter k 2598125430689 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1911
