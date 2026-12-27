set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3533.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3533, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3533 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3533.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3533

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










/-- Cell 0 at j = 3533: u = 0 + 3533*2 = 7066, B = 4070098, arrivals 92/157. -/
theorem cell0_arrivals :
    iter 92 4070098 = 1 ∧ iter 157 36630881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4070098 ↔ P 36630881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4070098 ≠ iter k 36630881 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3533: u = 1 + 3533*4 = 14133, B = 8140690, arrivals 93/93. -/
theorem cell1_arrivals :
    iter 93 8140690 = 1 ∧ iter 93 73266209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8140690 ↔ P 73266209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 71, value 173. -/
theorem cell1_meet : iter 71 8140690 = iter 71 73266209 := by
  decide +kernel
/-- Cell 2 at j = 3533: u = 7 + 3533*8 = 28271, B = 16284178, arrivals 67/113. -/
theorem cell2_arrivals :
    iter 67 16284178 = 1 ∧ iter 113 146557601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16284178 ↔ P 146557601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 16284178 = iter 112 146557601 := by
  decide +kernel
/-- Cell 3 at j = 3533: u = 11 + 3533*16 = 56539, B = 32566546, arrivals 95/95. -/
theorem cell3_arrivals :
    iter 95 32566546 = 1 ∧ iter 95 293098913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32566546 ↔ P 293098913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 53, value 9191. -/
theorem cell3_meet : iter 53 32566546 = iter 53 293098913 := by
  decide +kernel
/-- Cell 4 at j = 3533: u = 19 + 3533*32 = 113075, B = 65131282, arrivals 115/145. -/
theorem cell4_arrivals :
    iter 115 65131282 = 1 ∧ iter 145 586181537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65131282 ↔ P 586181537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 65131282 = iter 144 586181537 := by
  decide +kernel
/-- Cell 5 at j = 3533: u = 3 + 3533*64 = 226115, B = 130242322, arrivals 162/184. -/
theorem cell5_arrivals :
    iter 162 130242322 = 1 ∧ iter 184 1172180897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130242322 ↔ P 1172180897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 183, value 2. -/
theorem cell5_meet : iter 183 130242322 = iter 183 1172180897 := by
  decide +kernel
/-- Cell 6 at j = 3533: u = 99 + 3533*128 = 452323, B = 260538130, arrivals 174/136. -/
theorem cell6_arrivals :
    iter 174 260538130 = 1 ∧ iter 136 2344843169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260538130 ↔ P 2344843169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 173, value 2. -/
theorem cell6_meet : iter 173 260538130 = iter 173 2344843169 := by
  decide +kernel
/-- Cell 7 at j = 3533: u = 35 + 3533*256 = 904483, B = 520982290, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 520982290 = 1 ∧ iter 91 4688840609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520982290 ↔ P 4688840609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 58, value 1532. -/
theorem cell7_meet : iter 58 520982290 = iter 58 4688840609 := by
  decide +kernel
/-- Cell 8 at j = 3533: u = 419 + 3533*512 = 1809315, B = 1042165522, arrivals 92/157. -/
theorem cell8_arrivals :
    iter 92 1042165522 = 1 ∧ iter 157 9379489697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1042165522 ↔ P 9379489697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1042165522 ≠ iter k 9379489697 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3533: u = 675 + 3533*1024 = 3618467, B = 2084237074, arrivals 139/150. -/
theorem cell9_arrivals :
    iter 139 2084237074 = 1 ∧ iter 150 18758133665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2084237074 ↔ P 18758133665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2084237074 ≠ iter k 18758133665 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3533: u = 163 + 3533*2048 = 7235747, B = 4167790354, arrivals 167/189. -/
theorem cell10_arrivals :
    iter 167 4167790354 = 1 ∧ iter 189 37510113185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4167790354 ↔ P 37510113185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 4167790354 = iter 188 37510113185 := by
  decide +kernel
/-- Cell 11 at j = 3533: u = 1187 + 3533*4096 = 14472355, B = 8336076562, arrivals 141/225. -/
theorem cell11_arrivals :
    iter 141 8336076562 = 1 ∧ iter 225 75024689057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8336076562 ↔ P 75024689057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 224, value 2. -/
theorem cell11_meet : iter 224 8336076562 = iter 224 75024689057 := by
  decide +kernel
/-- Cell 12 at j = 3533: u = 7331 + 3533*8192 = 28949667, B = 16675008274, arrivals 180/199. -/
theorem cell12_arrivals :
    iter 180 16675008274 = 1 ∧ iter 199 150075074465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16675008274 ↔ P 150075074465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16675008274 ≠ iter k 150075074465 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3533: u = 3235 + 3533*16384 = 57887907, B = 33343434514, arrivals 105/192. -/
theorem cell13_arrivals :
    iter 105 33343434514 = 1 ∧ iter 192 300090910625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33343434514 ↔ P 300090910625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33343434514 ≠ iter k 300090910625 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3533: u = 11427 + 3533*32768 = 115780771, B = 66689724178, arrivals 190/144. -/
theorem cell14_arrivals :
    iter 190 66689724178 = 1 ∧ iter 144 600207517601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66689724178 ↔ P 600207517601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 66689724178 = iter 189 600207517601 := by
  decide +kernel
/-- Cell 16 at j = 3533: u = 27811 + 3533*131072 = 463105187, B = 266748587794, arrivals 184/157. -/
theorem cell16_arrivals :
    iter 184 266748587794 = 1 ∧ iter 157 2400737290145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266748587794 ↔ P 2400737290145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 266748587794 ≠ iter k 2400737290145 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3533: u = 224419 + 3533*262144 = 926379171, B = 533594402578, arrivals 82/196. -/
theorem cell17_arrivals :
    iter 82 533594402578 = 1 ∧ iter 196 4802349623201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533594402578 ↔ P 4802349623201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 195, value 2. -/
theorem cell17_meet : iter 195 533594402578 = iter 195 4802349623201 := by
  decide +kernel
/-- Cell 18 at j = 3533: u = 93347 + 3533*524288 = 1852402851, B = 1066984042258, arrivals 175/251. -/
theorem cell18_arrivals :
    iter 175 1066984042258 = 1 ∧ iter 251 9602856380321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1066984042258 ↔ P 9602856380321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 250, value 2. -/
theorem cell18_meet : iter 250 1066984042258 = iter 250 9602856380321 := by
  decide +kernel
/-- Cell 28 at j = 3533: u = 409824419 + 3533*452984832 = 1600805235875, B = 922063815864082, arrivals 210/202. -/
theorem cell28_arrivals :
    iter 210 922063815864082 = 1 ∧ iter 202 8298574342776737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 922063815864082 ↔ P 8298574342776737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 209, value 2. -/
theorem cell28_meet : iter 209 922063815864082 = iter 209 8298574342776737 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3533: [0, 8, 9, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4070098 ≠ iter k 36630881 ∧
    iter k 1042165522 ≠ iter k 9379489697 ∧
    iter k 2084237074 ≠ iter k 18758133665 ∧
    iter k 16675008274 ≠ iter k 150075074465 ∧
    iter k 33343434514 ≠ iter k 300090910625 ∧
    iter k 266748587794 ≠ iter k 2400737290145 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3533
