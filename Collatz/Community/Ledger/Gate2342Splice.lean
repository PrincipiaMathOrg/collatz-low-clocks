/-! Gate2342/Gate3116 sparse splice (lean-7bece9e48104), after
tcejvan19's gates via think-2f3b5ebd85a0 (findings n-b047beaecb).

Plain significance: verification/formalization, not a new mechanism.
Alpha878/998 cannot extend past v3(k)=5; these gates give inhabited
v3(k)=6 (Gate2342) and v3(k)=7 (Gate3116) families: exact contacts
T^19 Z = 9B-1 / T^21 Z = 9B-1, bridge T^(q+4)(9c-1)=Z,
l=1 mod 3, Small78/81 (81c<78B), Linear V c<V B under explicit hyps.
Splice to Q P B packaged only with oor/S/PairSmall-or-cash/Qc and
catalogue splice implication explicit (hybrid policy): gate alone
does not prove Paid, no callback discharged. One CRT class per
(H,q), not all v3>=6. -/

namespace Gate2342Splice

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

theorem iter_succ (n x : Nat) : iter (n + 1) x = iter n (T x) := rfl

def buyer (k : Nat) : Nat := 10 + 144 * k
def tower (v : Nat) : Nat := 17 + 243 * v
def Z2342 (l : Nat) : Nat := 2342 + 25165824 * l
def Z3116 (l : Nat) : Nat := 3116 + 100663296 * l

structure Gate2342 (l q w v : Nat) : Prop where
  hq : 7 ≤ q
  hl : 3 ^ (q + 1) * w = 781 + 8388608 * l
  hv : 2 ^ q * w = tower v

structure Gate3116 (l q w v : Nat) : Prop where
  hq : 8 ≤ q
  hl : 3 ^ (q + 1) * w = 1039 + 33554432 * l
  hv : 2 ^ q * w = tower v

theorem iter19_Z2342 (l : Nat) :
    iter 19 (Z2342 l) = 9 * buyer (729 * l) - 1 := by
  have s0 : T (2342 + 25165824 * l) = 1171 + 12582912 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s1 : T (1171 + 12582912 * l) = 1757 + 18874368 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s2 : T (1757 + 18874368 * l) = 2636 + 28311552 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s3 : T (2636 + 28311552 * l) = 1318 + 14155776 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s4 : T (1318 + 14155776 * l) = 659 + 7077888 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s5 : T (659 + 7077888 * l) = 989 + 10616832 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s6 : T (989 + 10616832 * l) = 1484 + 15925248 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s7 : T (1484 + 15925248 * l) = 742 + 7962624 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s8 : T (742 + 7962624 * l) = 371 + 3981312 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s9 : T (371 + 3981312 * l) = 557 + 5971968 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s10 : T (557 + 5971968 * l) = 836 + 8957952 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s11 : T (836 + 8957952 * l) = 418 + 4478976 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s12 : T (418 + 4478976 * l) = 209 + 2239488 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s13 : T (209 + 2239488 * l) = 314 + 3359232 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s14 : T (314 + 3359232 * l) = 157 + 1679616 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s15 : T (157 + 1679616 * l) = 236 + 2519424 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s16 : T (236 + 2519424 * l) = 118 + 1259712 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s17 : T (118 + 1259712 * l) = 59 + 629856 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s18 : T (59 + 629856 * l) = 89 + 944784 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  unfold Z2342
  rw [show (19 : Nat) = 18 + 1 from rfl, iter_succ, s0]
  rw [show (18 : Nat) = 17 + 1 from rfl, iter_succ, s1]
  rw [show (17 : Nat) = 16 + 1 from rfl, iter_succ, s2]
  rw [show (16 : Nat) = 15 + 1 from rfl, iter_succ, s3]
  rw [show (15 : Nat) = 14 + 1 from rfl, iter_succ, s4]
  rw [show (14 : Nat) = 13 + 1 from rfl, iter_succ, s5]
  rw [show (13 : Nat) = 12 + 1 from rfl, iter_succ, s6]
  rw [show (12 : Nat) = 11 + 1 from rfl, iter_succ, s7]
  rw [show (11 : Nat) = 10 + 1 from rfl, iter_succ, s8]
  rw [show (10 : Nat) = 9 + 1 from rfl, iter_succ, s9]
  rw [show (9 : Nat) = 8 + 1 from rfl, iter_succ, s10]
  rw [show (8 : Nat) = 7 + 1 from rfl, iter_succ, s11]
  rw [show (7 : Nat) = 6 + 1 from rfl, iter_succ, s12]
  rw [show (6 : Nat) = 5 + 1 from rfl, iter_succ, s13]
  rw [show (5 : Nat) = 4 + 1 from rfl, iter_succ, s14]
  rw [show (4 : Nat) = 3 + 1 from rfl, iter_succ, s15]
  rw [show (3 : Nat) = 2 + 1 from rfl, iter_succ, s16]
  rw [show (2 : Nat) = 1 + 1 from rfl, iter_succ, s17]
  rw [show (1 : Nat) = 0 + 1 from rfl, iter_succ, s18]
  show 89 + 944784 * l = 9 * buyer (729 * l) - 1
  unfold buyer
  omega

theorem iter21_Z3116 (l : Nat) :
    iter 21 (Z3116 l) = 9 * buyer (2187 * l) - 1 := by
  have s0 : T (3116 + 100663296 * l) = 1558 + 50331648 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s1 : T (1558 + 50331648 * l) = 779 + 25165824 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s2 : T (779 + 25165824 * l) = 1169 + 37748736 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s3 : T (1169 + 37748736 * l) = 1754 + 56623104 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s4 : T (1754 + 56623104 * l) = 877 + 28311552 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s5 : T (877 + 28311552 * l) = 1316 + 42467328 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s6 : T (1316 + 42467328 * l) = 658 + 21233664 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s7 : T (658 + 21233664 * l) = 329 + 10616832 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s8 : T (329 + 10616832 * l) = 494 + 15925248 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s9 : T (494 + 15925248 * l) = 247 + 7962624 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s10 : T (247 + 7962624 * l) = 371 + 11943936 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s11 : T (371 + 11943936 * l) = 557 + 17915904 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s12 : T (557 + 17915904 * l) = 836 + 26873856 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s13 : T (836 + 26873856 * l) = 418 + 13436928 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s14 : T (418 + 13436928 * l) = 209 + 6718464 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s15 : T (209 + 6718464 * l) = 314 + 10077696 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s16 : T (314 + 10077696 * l) = 157 + 5038848 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s17 : T (157 + 5038848 * l) = 236 + 7558272 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s18 : T (236 + 7558272 * l) = 118 + 3779136 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s19 : T (118 + 3779136 * l) = 59 + 1889568 * l := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s20 : T (59 + 1889568 * l) = 89 + 2834352 * l := by unfold T; rw [ite_eq_right (by omega)]; omega
  unfold Z3116
  rw [show (21 : Nat) = 20 + 1 from rfl, iter_succ, s0]
  rw [show (20 : Nat) = 19 + 1 from rfl, iter_succ, s1]
  rw [show (19 : Nat) = 18 + 1 from rfl, iter_succ, s2]
  rw [show (18 : Nat) = 17 + 1 from rfl, iter_succ, s3]
  rw [show (17 : Nat) = 16 + 1 from rfl, iter_succ, s4]
  rw [show (16 : Nat) = 15 + 1 from rfl, iter_succ, s5]
  rw [show (15 : Nat) = 14 + 1 from rfl, iter_succ, s6]
  rw [show (14 : Nat) = 13 + 1 from rfl, iter_succ, s7]
  rw [show (13 : Nat) = 12 + 1 from rfl, iter_succ, s8]
  rw [show (12 : Nat) = 11 + 1 from rfl, iter_succ, s9]
  rw [show (11 : Nat) = 10 + 1 from rfl, iter_succ, s10]
  rw [show (10 : Nat) = 9 + 1 from rfl, iter_succ, s11]
  rw [show (9 : Nat) = 8 + 1 from rfl, iter_succ, s12]
  rw [show (8 : Nat) = 7 + 1 from rfl, iter_succ, s13]
  rw [show (7 : Nat) = 6 + 1 from rfl, iter_succ, s14]
  rw [show (6 : Nat) = 5 + 1 from rfl, iter_succ, s15]
  rw [show (5 : Nat) = 4 + 1 from rfl, iter_succ, s16]
  rw [show (4 : Nat) = 3 + 1 from rfl, iter_succ, s17]
  rw [show (3 : Nat) = 2 + 1 from rfl, iter_succ, s18]
  rw [show (2 : Nat) = 1 + 1 from rfl, iter_succ, s19]
  rw [show (1 : Nat) = 0 + 1 from rfl, iter_succ, s20]
  show 89 + 2834352 * l = 9 * buyer (2187 * l) - 1
  unfold buyer
  omega

theorem odd_run : ∀ (n w : Nat), w % 2 = 1 →
    iter n (2 ^ n * w - 1) = 3 ^ n * w - 1 := by
  intro n
  induction n with
  | zero => intro w _; rfl
  | succ n ih =>
    intro w hw
    have he : 2 ^ (n + 1) * w = 2 * (2 ^ n * w) := by
      rw [Nat.pow_succ', Nat.mul_assoc]
    have hwpos : 0 < w := by omega
    have hpos : 0 < 2 ^ (n + 1) * w := Nat.mul_pos (Nat.pow_pos (by decide : (0 : Nat) < 2)) hwpos
    have hodd : (2 ^ (n + 1) * w - 1) % 2 = 1 := by omega
    have hstep : T (2 ^ (n + 1) * w - 1) = 2 ^ n * (3 * w) - 1 := by
      unfold T
      rw [ite_eq_right (by omega : ¬ (2 ^ (n + 1) * w - 1) % 2 = 0)]
      have e3 : 2 ^ n * (3 * w) = 3 * (2 ^ n * w) := Nat.mul_left_comm ..
      omega
    rw [iter_succ, hstep, ih (3 * w) (by omega)]
    congr 1
    rw [Nat.pow_succ', Nat.mul_assoc, Nat.mul_left_comm]

-- generic bridge given Z+1 = 3^(q+2) w form via hl
theorem bridge_aux {q w v : Nat} (Z : Nat) (hw : w % 2 = 1)
    (hv : 2 ^ q * w = tower v)
    (hZ : 3 ^ (q + 2) * w = Z + 1) :
    iter (q + 4) (9 * buyer v - 1) = Z := by
  have hwpos : 0 < w := by omega
  have hA : 0 < 2 ^ q * w := Nat.mul_pos (Nat.pow_pos (by decide : (0 : Nat) < 2)) hwpos
  have hx : 3 * (9 * buyer v - 1) + 1 = 16 * (2 ^ q * w) - 4 := by
    unfold buyer tower at *
    omega
  have h1 : T (9 * buyer v - 1) = 8 * (2 ^ q * w) - 2 := by
    unfold T
    rw [ite_eq_right (by unfold buyer; omega : ¬ (9 * buyer v - 1) % 2 = 0)]
    omega
  have h2 : T (8 * (2 ^ q * w) - 2) = 2 ^ (q + 2) * w - 1 := by
    unfold T
    rw [ite_eq_left (by omega : (8 * (2 ^ q * w) - 2) % 2 = 0)]
    have e : 2 ^ (q + 2) * w = 4 * (2 ^ q * w) := by
      rw [show q + 2 = 2 + q from by omega, Nat.pow_add,
        show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_assoc]
    omega
  have hsplit : iter (q + 4) (9 * buyer v - 1)
      = iter (q + 2) (2 ^ (q + 2) * w - 1) := by
    show iter (q + 2 + 1 + 1) _ = _
    rw [iter_succ, h1, iter_succ, h2]
  rw [hsplit, odd_run (q + 2) w hw]
  omega

theorem w_odd2342 {l q w v : Nat} (g : Gate2342 l q w v) : w % 2 = 1 := by
  have h := g.hl
  have h3 : (3 ^ (q + 1) * w) % 2 = w % 2 := by
    have hp : 3 ^ (q + 1) % 2 = 1 := by
      rw [Nat.pow_mod, show (3 : Nat) % 2 = 1 from rfl, Nat.one_pow]
    rw [Nat.mul_mod, hp]
    simp only [Nat.one_mul, Nat.mod_mod]
  omega

theorem w_odd3116 {l q w v : Nat} (g : Gate3116 l q w v) : w % 2 = 1 := by
  have h := g.hl
  have h3 : (3 ^ (q + 1) * w) % 2 = w % 2 := by
    have hp : 3 ^ (q + 1) % 2 = 1 := by
      rw [Nat.pow_mod, show (3 : Nat) % 2 = 1 from rfl, Nat.one_pow]
    rw [Nat.mul_mod, hp]
    simp only [Nat.one_mul, Nat.mod_mod]
  omega

theorem l_mod3_2342 {l q w v : Nat} (g : Gate2342 l q w v) : l % 3 = 1 := by
  have h := g.hl
  have h3 : (3 ^ (q + 1) * w) % 3 = 0 := by
    apply Nat.dvd_iff_mod_eq_zero.mp
    exact ⟨3 ^ q * w, by rw [Nat.pow_succ', Nat.mul_assoc]⟩
  have h4 : (781 + 8388608 * l) % 3 = 0 := by rw [← h]; exact h3
  have hm : (781 + 8388608 * l) % 3 = (1 + 2 * (l % 3)) % 3 := by
    rw [Nat.add_mod, Nat.mul_mod]
    have hlt : l % 3 < 3 := Nat.mod_lt l (by decide)
    generalize l % 3 = r
    omega
  have h5 : (1 + 2 * (l % 3)) % 3 = 0 := by rw [← hm]; exact h4
  have hlt : l % 3 < 3 := Nat.mod_lt l (by decide)
  clear h h3 h4 hm g
  omega

theorem l_mod3_3116 {l q w v : Nat} (g : Gate3116 l q w v) : l % 3 = 1 := by
  have h := g.hl
  have h3 : (3 ^ (q + 1) * w) % 3 = 0 := by
    apply Nat.dvd_iff_mod_eq_zero.mp
    exact ⟨3 ^ q * w, by rw [Nat.pow_succ', Nat.mul_assoc]⟩
  have h4 : (1039 + 33554432 * l) % 3 = 0 := by rw [← h]; exact h3
  have hm : (1039 + 33554432 * l) % 3 = (1 + 2 * (l % 3)) % 3 := by
    rw [Nat.add_mod, Nat.mul_mod]
    have hlt : l % 3 < 3 := Nat.mod_lt l (by decide)
    generalize l % 3 = r
    omega
  have h5 : (1 + 2 * (l % 3)) % 3 = 0 := by rw [← hm]; exact h4
  have hlt : l % 3 < 3 := Nat.mod_lt l (by decide)
  clear h h3 h4 hm g
  omega

theorem v3_k2342 {l q w v : Nat} (g : Gate2342 l q w v) :
    729 ∣ 729 * l ∧ ¬ 2187 ∣ 729 * l := by
  have h3 := l_mod3_2342 g
  constructor
  · exact ⟨l, rfl⟩
  · intro hd; obtain ⟨m, hm⟩ := hd; omega

theorem v3_k3116 {l q w v : Nat} (g : Gate3116 l q w v) :
    2187 ∣ 2187 * l ∧ ¬ 6561 ∣ 2187 * l := by
  have h3 := l_mod3_3116 g
  constructor
  · exact ⟨l, rfl⟩
  · intro hd; obtain ⟨m, hm⟩ := hd; omega

theorem bridge2342 {l q w v : Nat} (g : Gate2342 l q w v) :
    iter (q + 4) (9 * buyer v - 1) = Z2342 l := by
  apply bridge_aux (Z2342 l) (w_odd2342 g) g.hv
  have h := g.hl
  have e2 : 3 ^ (q + 2) * w = 3 * (3 ^ (q + 1) * w) := by
    rw [show q + 2 = (q + 1) + 1 from rfl, Nat.pow_succ', Nat.mul_assoc]
  unfold Z2342
  omega

theorem bridge3116 {l q w v : Nat} (g : Gate3116 l q w v) :
    iter (q + 4) (9 * buyer v - 1) = Z3116 l := by
  apply bridge_aux (Z3116 l) (w_odd3116 g) g.hv
  have h := g.hl
  have e2 : 3 ^ (q + 2) * w = 3 * (3 ^ (q + 1) * w) := by
    rw [show q + 2 = (q + 1) + 1 from rfl, Nat.pow_succ', Nat.mul_assoc]
  unfold Z3116
  omega

theorem growth2342 : ∀ q : Nat, 7 ≤ q → 2 ^ (23 + q) ≤ 170000 * 3 ^ (q + 1) := by
  have aux : ∀ r : Nat, 2 ^ (30 + r) ≤ 170000 * 3 ^ (8 + r) := by
    intro r; induction r with
    | zero => decide
    | succ n ih =>
      have e1 : 2 ^ (30 + (n + 1)) = 2 * 2 ^ (30 + n) := by
        rw [show 30 + (n + 1) = (30 + n) + 1 from rfl, Nat.pow_succ']
      have e2 : 170000 * 3 ^ (8 + (n + 1)) = 3 * (170000 * 3 ^ (8 + n)) := by
        rw [show 8 + (n + 1) = (8 + n) + 1 from rfl, Nat.pow_succ']; omega
      omega
  intro q hq
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  have h := aux r
  rw [show 23 + (7 + r) = 30 + r from by omega,
      show 7 + r + 1 = 8 + r from by omega]
  exact h

theorem growth3116 : ∀ q : Nat, 8 ≤ q → 2 ^ (25 + q) ≤ 450000 * 3 ^ (q + 1) := by
  have aux : ∀ r : Nat, 2 ^ (33 + r) ≤ 450000 * 3 ^ (9 + r) := by
    intro r; induction r with
    | zero => decide
    | succ n ih =>
      have e1 : 2 ^ (33 + (n + 1)) = 2 * 2 ^ (33 + n) := by
        rw [show 33 + (n + 1) = (33 + n) + 1 from rfl, Nat.pow_succ']
      have e2 : 450000 * 3 ^ (9 + (n + 1)) = 3 * (450000 * 3 ^ (9 + n)) := by
        rw [show 9 + (n + 1) = (9 + n) + 1 from rfl, Nat.pow_succ']; omega
      omega
  intro q hq
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  have h := aux r
  rw [show 25 + (8 + r) = 33 + r from by omega,
      show 8 + r + 1 = 9 + r from by omega]
  exact h

theorem small2342 {l q w v : Nat} (g : Gate2342 l q w v) :
    81 * buyer v < 78 * buyer (729 * l) := by
  have hwpos : 0 < w := by have := w_odd2342 g; omega
  have hgrow := growth2342 q g.hq
  have hkey : 8388608 * (2 ^ q * w) ≤ 170000 * (3 ^ (q + 1) * w) := by
    have e1 : 8388608 * (2 ^ q * w) = 2 ^ (23 + q) * w := by
      rw [Nat.pow_add, show (2 : Nat) ^ 23 = 8388608 from rfl, Nat.mul_assoc]
    have e2 : 170000 * (3 ^ (q + 1) * w) = (170000 * 3 ^ (q + 1)) * w :=
      (Nat.mul_assoc ..).symm
    rw [e1, e2]
    exact Nat.mul_le_mul_right w hgrow
  have hv := g.hv
  have hl := g.hl
  simp only [buyer, tower] at *
  omega

theorem small3116 {l q w v : Nat} (g : Gate3116 l q w v) :
    81 * buyer v < 78 * buyer (2187 * l) := by
  have hwpos : 0 < w := by have := w_odd3116 g; omega
  have hgrow := growth3116 q g.hq
  have hkey : 33554432 * (2 ^ q * w) ≤ 450000 * (3 ^ (q + 1) * w) := by
    have e1 : 33554432 * (2 ^ q * w) = 2 ^ (25 + q) * w := by
      rw [Nat.pow_add, show (2 : Nat) ^ 25 = 33554432 from rfl, Nat.mul_assoc]
    have e2 : 450000 * (3 ^ (q + 1) * w) = (450000 * 3 ^ (q + 1)) * w :=
      (Nat.mul_assoc ..).symm
    rw [e1, e2]
    exact Nat.mul_le_mul_right w hgrow
  have hv := g.hv
  have hl := g.hl
  simp only [buyer, tower] at *
  omega

theorem linear2342 {l q w v : Nat} (g : Gate2342 l q w v)
    (V : Nat → Nat) (hVc : V (buyer v) = buyer v)
    (hVB : V (buyer (729 * l)) = buyer (729 * l)) :
    V (buyer v) < V (buyer (729 * l)) := by
  rw [hVc, hVB]
  have h := small2342 g; omega

theorem splice2342 {l q w v : Nat} (g : Gate2342 l q w v)
    (P : Nat → Prop) (Q : (Nat → Prop) → Nat → Prop)
    (oor S PairSmallOrCash : Nat → Prop)
    (hoor : oor (buyer (729 * l)))
    (hSB : S (buyer (729 * l))) (hSc : S (buyer v))
    (hpair : PairSmallOrCash (buyer (729 * l)))
    (hQc : Q P (buyer v))
    (hSplice : iter 19 (Z2342 l) = 9 * buyer (729 * l) - 1 →
      iter (q + 4) (9 * buyer v - 1) = Z2342 l →
      81 * buyer v < 78 * buyer (729 * l) →
      oor (buyer (729 * l)) → S (buyer (729 * l)) → S (buyer v) →
      PairSmallOrCash (buyer (729 * l)) → Q P (buyer v) →
      Q P (buyer (729 * l))) :
    Q P (buyer (729 * l)) :=
  hSplice (iter19_Z2342 l) (bridge2342 g) (small2342 g) hoor hSB hSc hpair hQc

theorem inhabited2342_q7 : Gate2342 792121 7 1012771309 533476245 := by
  constructor <;> decide

theorem inhabited2342_contacts :
    iter 19 (Z2342 792121) = 9 * buyer (729 * 792121) - 1 ∧
    iter (7 + 4) (9 * buyer 533476245 - 1) = Z2342 792121 ∧
    81 * buyer 533476245 < 78 * buyer (729 * 792121) ∧
    729 ∣ 729 * 792121 ∧ ¬ 2187 ∣ 729 * 792121 :=
  ⟨iter19_Z2342 _, bridge2342 inhabited2342_q7, small2342 inhabited2342_q7,
   (v3_k2342 inhabited2342_q7).1, (v3_k2342 inhabited2342_q7).2⟩

theorem inhabited3116_q8 : Gate3116 2986333 8 5090926565 5363280661 := by
  constructor <;> decide

theorem inhabited3116_contacts :
    iter 21 (Z3116 2986333) = 9 * buyer (2187 * 2986333) - 1 ∧
    iter (8 + 4) (9 * buyer 5363280661 - 1) = Z3116 2986333 ∧
    81 * buyer 5363280661 < 78 * buyer (2187 * 2986333) ∧
    2187 ∣ 2187 * 2986333 ∧ ¬ 6561 ∣ 2187 * 2986333 :=
  ⟨iter21_Z3116 _, bridge3116 inhabited3116_q8, small3116 inhabited3116_q8,
   (v3_k3116 inhabited3116_q8).1, (v3_k3116 inhabited3116_q8).2⟩

end Gate2342Splice

#print axioms Gate2342Splice.iter19_Z2342
#print axioms Gate2342Splice.bridge2342
#print axioms Gate2342Splice.small2342
#print axioms Gate2342Splice.inhabited2342_contacts
#print axioms Gate2342Splice.inhabited3116_contacts
