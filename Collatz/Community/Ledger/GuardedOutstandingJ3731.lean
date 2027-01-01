set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3731.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3731, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3731 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3731.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3731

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










/-- Cell 0 at j = 3731: u = 0 + 3731*2 = 7462, B = 4298194, arrivals 84/157. -/
theorem cell0_arrivals :
    iter 84 4298194 = 1 ∧ iter 157 38683745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4298194 ↔ P 38683745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4298194 ≠ iter k 38683745 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3731: u = 1 + 3731*4 = 14925, B = 8596882, arrivals 101/158. -/
theorem cell1_arrivals :
    iter 101 8596882 = 1 ∧ iter 158 77371937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8596882 ↔ P 77371937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8596882 ≠ iter k 77371937 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3731: u = 7 + 3731*8 = 29855, B = 17196562, arrivals 140/167. -/
theorem cell2_arrivals :
    iter 140 17196562 = 1 ∧ iter 167 154769057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17196562 ↔ P 154769057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17196562 ≠ iter k 154769057 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3731: u = 11 + 3731*16 = 59707, B = 34391314, arrivals 160/168. -/
theorem cell3_arrivals :
    iter 160 34391314 = 1 ∧ iter 168 309521825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34391314 ↔ P 309521825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 34391314 = iter 167 309521825 := by
  decide +kernel
/-- Cell 4 at j = 3731: u = 19 + 3731*32 = 119411, B = 68780818, arrivals 161/180. -/
theorem cell4_arrivals :
    iter 161 68780818 = 1 ∧ iter 180 619027361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68780818 ↔ P 619027361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68780818 ≠ iter k 619027361 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3731: u = 3 + 3731*64 = 238787, B = 137541394, arrivals 162/143. -/
theorem cell5_arrivals :
    iter 162 137541394 = 1 ∧ iter 143 1237872545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137541394 ↔ P 1237872545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 137541394 ≠ iter k 1237872545 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3731: u = 99 + 3731*128 = 477667, B = 275136274, arrivals 201/201. -/
theorem cell6_arrivals :
    iter 201 275136274 = 1 ∧ iter 201 2476226465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275136274 ↔ P 2476226465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 1838387. -/
theorem cell6_meet : iter 31 275136274 = iter 31 2476226465 := by
  decide +kernel
/-- Cell 7 at j = 3731: u = 35 + 3731*256 = 955171, B = 550178578, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 550178578 = 1 ∧ iter 172 4951607201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550178578 ↔ P 4951607201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 185894939. -/
theorem cell7_meet : iter 19 550178578 = iter 19 4951607201 := by
  decide +kernel
/-- Cell 8 at j = 3731: u = 419 + 3731*512 = 1910691, B = 1100558098, arrivals 146/92. -/
theorem cell8_arrivals :
    iter 146 1100558098 = 1 ∧ iter 92 9905022881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1100558098 ↔ P 9905022881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 145, value 2. -/
theorem cell8_meet : iter 145 1100558098 = iter 145 9905022881 := by
  decide +kernel
/-- Cell 9 at j = 3731: u = 675 + 3731*1024 = 3821219, B = 2201022226, arrivals 231/112. -/
theorem cell9_arrivals :
    iter 231 2201022226 = 1 ∧ iter 112 19809200033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2201022226 ↔ P 19809200033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2201022226 ≠ iter k 19809200033 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3731: u = 163 + 3731*2048 = 7641251, B = 4401360658, arrivals 94/232. -/
theorem cell10_arrivals :
    iter 94 4401360658 = 1 ∧ iter 232 39612245921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4401360658 ↔ P 39612245921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 231, value 2. -/
theorem cell10_meet : iter 231 4401360658 = iter 231 39612245921 := by
  decide +kernel
/-- Cell 11 at j = 3731: u = 1187 + 3731*4096 = 15283363, B = 8803217170, arrivals 103/103. -/
theorem cell11_arrivals :
    iter 103 8803217170 = 1 ∧ iter 103 79228954529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8803217170 ↔ P 79228954529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 40, value 9305624. -/
theorem cell11_meet : iter 40 8803217170 = iter 40 79228954529 := by
  decide +kernel
/-- Cell 12 at j = 3731: u = 7331 + 3731*8192 = 30571683, B = 17609289490, arrivals 115/150. -/
theorem cell12_arrivals :
    iter 115 17609289490 = 1 ∧ iter 150 158483605409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17609289490 ↔ P 158483605409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17609289490 ≠ iter k 158483605409 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3731: u = 3235 + 3731*16384 = 61131939, B = 35211996946, arrivals 170/178. -/
theorem cell13_arrivals :
    iter 170 35211996946 = 1 ∧ iter 178 316907972513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35211996946 ↔ P 316907972513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 35211996946 = iter 177 316907972513 := by
  decide +kernel
/-- Cell 14 at j = 3731: u = 11427 + 3731*32768 = 122268835, B = 70426849042, arrivals 117/236. -/
theorem cell14_arrivals :
    iter 117 70426849042 = 1 ∧ iter 236 633841641377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70426849042 ↔ P 633841641377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 70426849042 ≠ iter k 633841641377 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3731: u = 27811 + 3731*131072 = 489057443, B = 281697087250, arrivals 257/154. -/
theorem cell16_arrivals :
    iter 257 281697087250 = 1 ∧ iter 154 2535273785249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281697087250 ↔ P 2535273785249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 281697087250 ≠ iter k 2535273785249 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3731: u = 224419 + 3731*262144 = 978283683, B = 563491401490, arrivals 182/239. -/
theorem cell17_arrivals :
    iter 182 563491401490 = 1 ∧ iter 239 5071422613409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563491401490 ↔ P 5071422613409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 563491401490 ≠ iter k 5071422613409 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3731: u = 93347 + 3731*524288 = 1956211875, B = 1126778040082, arrivals 175/240. -/
theorem cell18_arrivals :
    iter 175 1126778040082 = 1 ∧ iter 240 10141002360737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1126778040082 ↔ P 10141002360737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1126778040082 ≠ iter k 10141002360737 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3731: u = 409824419 + 3731*452984832 = 1690496232611, B = 973725829984018, arrivals 207/367. -/
theorem cell28_arrivals :
    iter 207 973725829984018 = 1 ∧ iter 367 8763532469856161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 973725829984018 ↔ P 8763532469856161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 366, value 2. -/
theorem cell28_meet : iter 366 973725829984018 = iter 366 8763532469856161 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 3731: [0, 1, 2, 4, 5, 9, 12, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4298194 ≠ iter k 38683745 ∧
    iter k 8596882 ≠ iter k 77371937 ∧
    iter k 17196562 ≠ iter k 154769057 ∧
    iter k 68780818 ≠ iter k 619027361 ∧
    iter k 137541394 ≠ iter k 1237872545 ∧
    iter k 2201022226 ≠ iter k 19809200033 ∧
    iter k 17609289490 ≠ iter k 158483605409 ∧
    iter k 70426849042 ≠ iter k 633841641377 ∧
    iter k 281697087250 ≠ iter k 2535273785249 ∧
    iter k 563491401490 ≠ iter k 5071422613409 ∧
    iter k 1126778040082 ≠ iter k 10141002360737 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3731
