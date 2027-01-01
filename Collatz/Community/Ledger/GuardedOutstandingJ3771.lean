set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3771.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3771, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3771 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3771.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3771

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










/-- Cell 0 at j = 3771: u = 0 + 3771*2 = 7542, B = 4344274, arrivals 49/203. -/
theorem cell0_arrivals :
    iter 49 4344274 = 1 ∧ iter 203 39098465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4344274 ↔ P 39098465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 202, value 2. -/
theorem cell0_meet : iter 202 4344274 = iter 202 39098465 := by
  decide +kernel
/-- Cell 1 at j = 3771: u = 1 + 3771*4 = 15085, B = 8689042, arrivals 66/120. -/
theorem cell1_arrivals :
    iter 66 8689042 = 1 ∧ iter 120 78201377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8689042 ↔ P 78201377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 8689042 = iter 119 78201377 := by
  decide +kernel
/-- Cell 2 at j = 3771: u = 7 + 3771*8 = 30175, B = 17380882, arrivals 121/148. -/
theorem cell2_arrivals :
    iter 121 17380882 = 1 ∧ iter 148 156427937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17380882 ↔ P 156427937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17380882 ≠ iter k 156427937 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3771: u = 11 + 3771*16 = 60347, B = 34759954, arrivals 122/149. -/
theorem cell3_arrivals :
    iter 122 34759954 = 1 ∧ iter 149 312839585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34759954 ↔ P 312839585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34759954 ≠ iter k 312839585 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3771: u = 19 + 3771*32 = 120691, B = 69518098, arrivals 85/153. -/
theorem cell4_arrivals :
    iter 85 69518098 = 1 ∧ iter 153 625662881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69518098 ↔ P 625662881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 69518098 = iter 152 625662881 := by
  decide +kernel
/-- Cell 5 at j = 3771: u = 3 + 3771*64 = 241347, B = 139015954, arrivals 124/108. -/
theorem cell5_arrivals :
    iter 124 139015954 = 1 ∧ iter 108 1251143585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139015954 ↔ P 1251143585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 123, value 2. -/
theorem cell5_meet : iter 123 139015954 = iter 123 1251143585 := by
  decide +kernel
/-- Cell 6 at j = 3771: u = 99 + 3771*128 = 482787, B = 278085394, arrivals 139/228. -/
theorem cell6_arrivals :
    iter 139 278085394 = 1 ∧ iter 228 2502768545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278085394 ↔ P 2502768545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 278085394 ≠ iter k 2502768545 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3771: u = 35 + 3771*256 = 965411, B = 556076818, arrivals 172/164. -/
theorem cell7_arrivals :
    iter 172 556076818 = 1 ∧ iter 164 5004691361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556076818 ↔ P 5004691361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 171, value 2. -/
theorem cell7_meet : iter 171 556076818 = iter 171 5004691361 := by
  decide +kernel
/-- Cell 8 at j = 3771: u = 419 + 3771*512 = 1931171, B = 1112354578, arrivals 154/141. -/
theorem cell8_arrivals :
    iter 154 1112354578 = 1 ∧ iter 141 10011191201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1112354578 ↔ P 10011191201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1112354578 ≠ iter k 10011191201 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3771: u = 675 + 3771*1024 = 3862179, B = 2224615186, arrivals 128/155. -/
theorem cell9_arrivals :
    iter 128 2224615186 = 1 ∧ iter 155 20021536673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2224615186 ↔ P 20021536673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2224615186 ≠ iter k 20021536673 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3771: u = 163 + 3771*2048 = 7723171, B = 4448546578, arrivals 129/129. -/
theorem cell10_arrivals :
    iter 129 4448546578 = 1 ∧ iter 129 40036919201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4448546578 ↔ P 40036919201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 33, value 2477000. -/
theorem cell10_meet : iter 33 4448546578 = iter 33 40036919201 := by
  decide +kernel
/-- Cell 11 at j = 3771: u = 1187 + 3771*4096 = 15447203, B = 8897589010, arrivals 130/214. -/
theorem cell11_arrivals :
    iter 130 8897589010 = 1 ∧ iter 214 80078301089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8897589010 ↔ P 80078301089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 213, value 2. -/
theorem cell11_meet : iter 213 8897589010 = iter 213 80078301089 := by
  decide +kernel
/-- Cell 12 at j = 3771: u = 7331 + 3771*8192 = 30899363, B = 17798033170, arrivals 215/215. -/
theorem cell12_arrivals :
    iter 215 17798033170 = 1 ∧ iter 215 160182298529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17798033170 ↔ P 160182298529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 197, value 101. -/
theorem cell12_meet : iter 197 17798033170 = iter 197 160182298529 := by
  decide +kernel
/-- Cell 13 at j = 3771: u = 3235 + 3771*16384 = 61787299, B = 35589484306, arrivals 116/116. -/
theorem cell13_arrivals :
    iter 116 35589484306 = 1 ∧ iter 116 320305358753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35589484306 ↔ P 320305358753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 37, value 902894384. -/
theorem cell13_meet : iter 37 35589484306 = iter 37 320305358753 := by
  decide +kernel
/-- Cell 14 at j = 3771: u = 11427 + 3771*32768 = 123579555, B = 71181823762, arrivals 255/179. -/
theorem cell14_arrivals :
    iter 255 71181823762 = 1 ∧ iter 179 640636413857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71181823762 ↔ P 640636413857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 254, value 2. -/
theorem cell14_meet : iter 254 71181823762 = iter 254 640636413857 := by
  decide +kernel
/-- Cell 16 at j = 3771: u = 27811 + 3771*131072 = 494300323, B = 284716986130, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 284716986130 = 1 ∧ iter 149 2562452875169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284716986130 ↔ P 2562452875169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 563674718. -/
theorem cell16_meet : iter 28 284716986130 = iter 28 2562452875169 := by
  decide +kernel
/-- Cell 17 at j = 3771: u = 224419 + 3771*262144 = 988769443, B = 569531199250, arrivals 182/193. -/
theorem cell17_arrivals :
    iter 182 569531199250 = 1 ∧ iter 193 5125780793249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569531199250 ↔ P 5125780793249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 569531199250 ≠ iter k 5125780793249 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3771: u = 93347 + 3771*524288 = 1977183395, B = 1138857635602, arrivals 175/221. -/
theorem cell18_arrivals :
    iter 175 1138857635602 = 1 ∧ iter 221 10249718720417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1138857635602 ↔ P 10249718720417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 220, value 2. -/
theorem cell18_meet : iter 220 1138857635602 = iter 220 10249718720417 := by
  decide +kernel
/-- Cell 28 at j = 3771: u = 409824419 + 3771*452984832 = 1708615625891, B = 984162600513298, arrivals 172/245. -/
theorem cell28_arrivals :
    iter 172 984162600513298 = 1 ∧ iter 245 8857463404619681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 984162600513298 ↔ P 8857463404619681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 984162600513298 ≠ iter k 8857463404619681 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3771: [2, 3, 6, 8, 9, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17380882 ≠ iter k 156427937 ∧
    iter k 34759954 ≠ iter k 312839585 ∧
    iter k 278085394 ≠ iter k 2502768545 ∧
    iter k 1112354578 ≠ iter k 10011191201 ∧
    iter k 2224615186 ≠ iter k 20021536673 ∧
    iter k 569531199250 ≠ iter k 5125780793249 ∧
    iter k 984162600513298 ≠ iter k 8857463404619681 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3771
