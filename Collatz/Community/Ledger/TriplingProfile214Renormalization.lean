import Collatz.Community.Ledger.TriplingProfile214RepeatedReceiver
import Collatz.Community.Ledger.TriplingProfile214CompensatedResidue



namespace CollatzConjecture.TriplingProfile214Renormalization

open TriplingProfile214CompensatedReceiver

variable {P : Nat → Prop}

theorem physical_of_gate (L : OrdinaryLaws P) (j : Nat)
    (gate : P (144 * j + 10) ↔ P (9 * (144 * j + 10) - 1)) :
    P (72 * j + 5) ↔ P (1458 * j + 101) := by
  have hright : 9 * (144 * j + 10) - 1 = 1296 * j + 89 := by omega
  have heven : P (144 * j + 10) ↔ P (72 * j + 5) := by
    convert L.even (72 * j + 5) using 2 <;> ring
  rw [hright] at gate
  exact heven.symm.trans (gate.trans (profile_upper L j))

/-- A genuine earlier-Q relay at the exact original parent's price. Both
convergence labels are supplied by the old parent's interval, never B'. -/
theorem relay_of_interval {V : Nat → Nat} (L : OrdinaryLaws P)
    (interval : ∀ C x : Nat, 0 < x → 38 * x < C →
      (∀ c : Nat, 0 < c → c % 9 = 1 → c < C → (P c ↔ P (9 * c - 1))) →
      (P x ↔ P 1))
    (k j x x' : Nat)
    (dominated : ∀ c, V c ≤ 1769481 * c)
    (atParent : V (144 * k + 10) = 144 * k + 10)
    (original : ∀ c : Nat, 0 < c → c % 9 = 1 → V c < V (144 * k + 10) →
      (P c ↔ P (9 * c - 1)))
    (actualPrice : V (144 * j + 10) < 144 * k + 10)
    (hx : 0 < x) (paid : (38 * 1769481) * x < 144 * k + 10)
    (path : P (72 * k + 5) ↔ P x)
    (hx' : 0 < x') (paid' : (38 * 1769481) * x' < 144 * k + 10)
    (path' : P (72 * j + 5) ↔ P x')
    (transport : P (1458 * k + 101) ↔ P (1458 * j + 101)) :
    P (144 * k + 10) ↔ P (1296 * k + 89) := by
  have hjpos : 0 < 144 * j + 10 := Nat.lt_add_left _ (by decide : 0 < 10)
  have hjmod : (144 * j + 10) % 9 = 1 := by clear * - j; omega
  have hp : V (144 * j + 10) < V (144 * k + 10) := by rw [atParent]; exact actualPrice
  have gate := original (144 * j + 10) hjpos hjmod hp
  have helper := physical_of_gate L j gate
  have oldLower : P (72 * k + 5) ↔ P 1 :=
    path.trans (wallet38 interval dominated atParent original hx paid)
  have newLower : P (72 * j + 5) ↔ P 1 :=
    path'.trans (wallet38 interval dominated atParent original hx' paid')
  have oldUpper : P (1458 * k + 101) ↔ P 1 :=
    transport.trans (helper.symm.trans newLower)
  calc
    P (144 * k + 10) ↔ P (72 * k + 5) := by
      convert L.even (72 * k + 5) using 2 <;> ring
    _ ↔ P 1 := oldLower
    _ ↔ P (1458 * k + 101) := oldUpper.symm
    _ ↔ P (1296 * k + 89) := (profile_upper L k).symm

theorem physical_coordinate (Q : Nat) (admit : Q % 243 = 34) (evenQ : Q % 2 = 0) :
    ∃ j, 27 * (72 * j + 5) + 1 = 4 * Q := by
  refine ⟨Q / 486, ?_⟩
  omega

theorem lower_pair_path (L : OrdinaryLaws P) (r H t u m : Nat)
    (scale : 4 * 2 ^ H = 64 * 4 ^ r)
    (profile : 27 * u + 1 = 4 * 2 ^ (H + t) * m) :
    P u ↔ P (1 + 3 ^ r * (2 ^ t * m)) := by
  have hs : 27 * u + 1 = 64 * (4 ^ r * (2 ^ t * m)) := by
    calc
      27 * u + 1 = 4 * 2 ^ (H + t) * m := profile
      _ = (4 * 2 ^ H) * (2 ^ t * m) := by rw [pow_add]; ring
      _ = 64 * (4 ^ r * (2 ^ t * m)) := by rw [scale]; ring
  obtain ⟨a, hu, hz⟩ := lower_coordinates r u (2 ^ t * m) hs
  exact lower_arm L r u a (2 ^ t * m) hu hz

theorem relay_budget (C f A K M Q a b B : Nat) (hb : 0 < b) (hK : 0 < K)
    (hab : a ≤ b) (crest : A * b + K = M * Q)
    (parent : 27 * B + 2 = 8 * Q) (scalar : 4 * C * f * M < A)
    (large : 108 * C + 8 < 5 * Q) : C * (1 + f * a) < B := by
  have h1 := Nat.mul_le_mul_left (M * (4 * C * f)) hab
  have h2 := Nat.mul_lt_mul_of_pos_right scalar hb
  have h3 : A * b < M * Q := by omega
  have ht : M * (4 * C * f * a) < M * Q := by nlinarith only [h1, h2, h3]
  have hs : 4 * C * f * a < Q := Nat.lt_of_mul_lt_mul_left ht
  nlinarith only [hs, parent, large]

#print axioms relay_of_interval
#print axioms lower_pair_path
#print axioms relay_budget

end CollatzConjecture.TriplingProfile214Renormalization


namespace CollatzConjecture.TriplingProfile214Renormalization

open TriplingProfile214CompensatedReceiver

variable {P : Nat → Prop}

def wallet : Nat := 38 * 1769481

theorem power_even (h w : Nat) (hh : 0 < h) : (2 ^ h * w) % 2 = 0 := by
  have hd : 2 ∣ 2 ^ h := by simpa using Nat.pow_dvd_pow 2 hh
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd w)

theorem old_large (q w : Nat) (hw : 0 < w) :
    108 * wallet + 8 < 5 * (2 ^ (120 + q) * w) := by
  have bound : (2 : Nat) ^ 120 ≤ 2 ^ (120 + q) * w := by
    calc
      (2 : Nat) ^ 120 ≤ 2 ^ (120 + q) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
      _ ≤ 2 ^ (120 + q) * w :=
        (Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ hw)
  exact (by decide : 108 * wallet + 8 < 5 * (2 : Nat) ^ 120).trans_le
    (Nat.mul_le_mul_left 5 bound)

theorem phase1_lower_paid (t m Q B : Nat) (hm : 0 < m)
    (crest : 3 ^ (66 + t) * m + 14914901 = 2 ^ 27 * Q)
    (parent : 27 * B + 2 = 8 * Q) (large : 108 * wallet + 8 < 5 * Q) :
    wallet * (1 + 3 ^ 31 * (2 ^ t * m)) < B := by
  have hab := Nat.mul_le_mul_right m (Nat.pow_le_pow_left (by decide : 2 ≤ 3) t)
  have he : 3 ^ 66 * (3 ^ t * m) + 14914901 = 2 ^ 27 * Q := by
    rw [pow_add 3 66 t] at crest
    simpa only [Nat.mul_assoc] using crest
  exact relay_budget wallet (3 ^ 31) (3 ^ 66) 14914901 (2 ^ 27) Q
    (2 ^ t * m) (3 ^ t * m) B (Nat.mul_pos (pow_pos (by decide) _) hm)
    (by decide) hab he parent (by decide) large

theorem complement_lower_paid (t m Q B : Nat) (hm : 0 < m)
    (crest : 3 ^ (53 + t) * m + 87551 = 2 ^ 17 * Q)
    (parent : 27 * B + 2 = 8 * Q) (large : 108 * wallet + 8 < 5 * Q) :
    wallet * (1 + 3 ^ 24 * (2 ^ t * m)) < B := by
  have hab := Nat.mul_le_mul_right m (Nat.pow_le_pow_left (by decide : 2 ≤ 3) t)
  have he : 3 ^ 53 * (3 ^ t * m) + 87551 = 2 ^ 17 * Q := by
    rw [pow_add 3 53 t] at crest
    simpa only [Nat.mul_assoc] using crest
  exact relay_budget wallet (3 ^ 24) (3 ^ 53) 87551 (2 ^ 17) Q
    (2 ^ t * m) (3 ^ t * m) B (Nat.mul_pos (pow_pos (by decide) _) hm)
    (by decide) hab he parent (by decide) large

theorem phase1_transport (L : OrdinaryLaws P) (h w t m v v' : Nat)
    (hw : 0 < w) (hm : 0 < m)
    (oldHeight : v + 1 = 3 * 2 ^ h * w) (mark : (3 ^ h * w) % 4 = 1)
    (crest : 3 ^ (66 + t) * m + 14914901 = 2 ^ 27 * (2 ^ h * w))
    (newHeight : v' + 1 = 3 * 2 ^ (66 + t) * m) : P v ↔ P v' := by
  let y := achain 6 (2 * v + 1)
  have hy : y + 2731 = 24576 * (2 ^ h * w) :=
    b14_chain_coordinate _ v (by nlinarith only [oldHeight])
  have matchEq : 3 ^ (66 + t) * (3 * m) = 2 ^ 14 * y + 1 := by
    nlinarith only [hy, crest]
  have hv' : v' = 2 ^ (66 + t) * (3 * m) - 1 := by
    have he : v' + 1 = 2 ^ (66 + t) * (3 * m) := by nlinarith only [newHeight]
    omega
  have newPath : P v' ↔ P y := by
    rw [hv']
    exact inverse_block L (66 + t) 14 (3 * m) y (by omega) matchEq
  have chain : P y ↔ P (2 * v + 1) := achain_label L 6 _ (by clear * - v; omega)
  have oldPath : P y ↔ P v := chain.trans (actual_companion L h w v hw oldHeight mark)
  exact oldPath.symm.trans newPath.symm

theorem complement_chain_coordinate (Q : Nat) (hq : 0 < Q) :
    achain 4 (Q - 1) + 171 = 256 * Q := by
  have hc := achain_closed 4 (Q - 1)
  norm_num only [Nat.reducePow] at hc
  have hs := Nat.sub_add_cancel hq
  nlinarith only [hc, hs]

theorem complement_transport (L : OrdinaryLaws P) (h w t m v v' : Nat)
    (hh : 0 < h) (hw : 0 < w) (hm : 0 < m)
    (oldHeight : v + 1 = 3 * 2 ^ h * w) (mark : (3 ^ h * w) % 4 = 3)
    (crest : 3 ^ (53 + t) * m + 87551 = 2 ^ 17 * (2 ^ h * w))
    (newHeight : v' + 1 = 3 * 2 ^ (52 + t) * m) : P v ↔ P v' := by
  let Q := 2 ^ h * w
  let y := achain 4 (Q - 1)
  have hQ : 0 < Q := Nat.mul_pos (pow_pos (by decide) _) hw
  have hy : y + 171 = 256 * Q := complement_chain_coordinate Q hQ
  have hp : 3 ^ (53 + t) * m = 3 * (3 ^ (52 + t) * m) := by
    rw [show 53 + t = (52 + t) + 1 by omega, pow_succ]
    ring
  have matchEq : 3 ^ (52 + t) * (3 * m) = 2 ^ 9 * y + 1 := by
    change 3 ^ (53 + t) * m + 87551 = 2 ^ 17 * Q at crest
    nlinarith only [hy, crest, hp]
  have hv' : v' = 2 ^ (52 + t) * (3 * m) - 1 := by
    have he : v' + 1 = 2 ^ (52 + t) * (3 * m) := by nlinarith only [newHeight]
    omega
  have newPath : P v' ↔ P y := by
    rw [hv']
    exact inverse_block L (52 + t) 9 (3 * m) y (by omega) matchEq
  have hmod : Q % 2 = 0 := power_even h w hh
  have oddSeed : (Q - 1) % 2 = 1 := by omega
  have chain : P y ↔ P (Q - 1) := achain_label L 4 _ oddSeed
  have oldPath : P y ↔ P v := chain.trans (complementary_label L h w v hw oldHeight mark)
  exact oldPath.symm.trans newPath.symm

#print axioms phase1_lower_paid
#print axioms complement_lower_paid
#print axioms phase1_transport
#print axioms complement_transport

end CollatzConjecture.TriplingProfile214Renormalization


namespace CollatzConjecture.TriplingProfile214Renormalization

open TriplingProfile214CompensatedReceiver

variable {P : Nat → Prop}

theorem phase1_relay_of_interval {V : Nat → Nat} (L : OrdinaryLaws P)
    (interval : ∀ C x : Nat, 0 < x → 38 * x < C →
      (∀ c : Nat, 0 < c → c % 9 = 1 → c < C → (P c ↔ P (9 * c - 1))) →
      (P x ↔ P 1))
    (k q w t m j : Nat) (hw : 0 < w) (hm : 0 < m)
    (dominated : ∀ c, V c ≤ 1769481 * c)
    (atParent : V (144 * k + 10) = 144 * k + 10)
    (original : ∀ c : Nat, 0 < c → c % 9 = 1 → V c < V (144 * k + 10) →
      (P c ↔ P (9 * c - 1)))
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ (120 + q) * w)
    (mark : (3 ^ (120 + q) * w) % 4 = 1)
    (crest : 3 ^ (66 + t) * m + 14914901 = 2 ^ 27 * (2 ^ (120 + q) * w))
    (helperProfile : 27 * (72 * j + 5) + 1 = 4 * 2 ^ (66 + t) * m)
    (actualPrice : V (144 * j + 10) < 144 * k + 10) :
    P (144 * k + 10) ↔ P (1296 * k + 89) := by
  obtain ⟨x, hx, paid, path⟩ := lower_r58 L q (72 * k + 5) (144 * k + 10) w hw
    (by clear * - k; omega) profile
  have parent : 27 * (144 * k + 10) + 2 = 8 * (2 ^ (120 + q) * w) := by
    nlinarith only [profile]
  have paid' : wallet * (1 + 3 ^ 31 * (2 ^ t * m)) < 144 * k + 10 :=
    phase1_lower_paid t m _ _ hm crest parent (old_large q w hw)
  have path' : P (72 * j + 5) ↔ P (1 + 3 ^ 31 * (2 ^ t * m)) :=
    lower_pair_path L 31 66 t (72 * j + 5) m (by decide) helperProfile
  have oldHeight : (1458 * k + 101) + 1 = 3 * 2 ^ (120 + q) * w := by
    nlinarith only [profile]
  have newHeight : (1458 * j + 101) + 1 = 3 * 2 ^ (66 + t) * m := by
    nlinarith only [helperProfile]
  have transport := phase1_transport L (120 + q) w t m (1458 * k + 101)
    (1458 * j + 101) hw hm oldHeight mark crest newHeight
  exact relay_of_interval L interval k j x (1 + 3 ^ 31 * (2 ^ t * m)) dominated
    atParent original actualPrice hx paid path (Nat.lt_add_right _ Nat.zero_lt_one) paid' path' transport

theorem complement_relay_of_interval {V : Nat → Nat} (L : OrdinaryLaws P)
    (interval : ∀ C x : Nat, 0 < x → 38 * x < C →
      (∀ c : Nat, 0 < c → c % 9 = 1 → c < C → (P c ↔ P (9 * c - 1))) →
      (P x ↔ P 1))
    (k q w t m j : Nat) (hw : 0 < w) (hm : 0 < m)
    (dominated : ∀ c, V c ≤ 1769481 * c)
    (atParent : V (144 * k + 10) = 144 * k + 10)
    (original : ∀ c : Nat, 0 < c → c % 9 = 1 → V c < V (144 * k + 10) →
      (P c ↔ P (9 * c - 1)))
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ (120 + q) * w)
    (mark : (3 ^ (120 + q) * w) % 4 = 3)
    (crest : 3 ^ (53 + t) * m + 87551 = 2 ^ 17 * (2 ^ (120 + q) * w))
    (helperProfile : 27 * (72 * j + 5) + 1 = 4 * 2 ^ (52 + t) * m)
    (actualPrice : V (144 * j + 10) < 144 * k + 10) :
    P (144 * k + 10) ↔ P (1296 * k + 89) := by
  obtain ⟨x, hx, paid, path⟩ := lower_r58 L q (72 * k + 5) (144 * k + 10) w hw
    (by clear * - k; omega) profile
  have parent : 27 * (144 * k + 10) + 2 = 8 * (2 ^ (120 + q) * w) := by
    nlinarith only [profile]
  have paid' : wallet * (1 + 3 ^ 24 * (2 ^ t * m)) < 144 * k + 10 :=
    complement_lower_paid t m _ _ hm crest parent (old_large q w hw)
  have path' : P (72 * j + 5) ↔ P (1 + 3 ^ 24 * (2 ^ t * m)) :=
    lower_pair_path L 24 52 t (72 * j + 5) m (by decide) helperProfile
  have oldHeight : (1458 * k + 101) + 1 = 3 * 2 ^ (120 + q) * w := by
    nlinarith only [profile]
  have newHeight : (1458 * j + 101) + 1 = 3 * 2 ^ (52 + t) * m := by
    nlinarith only [helperProfile]
  have transport := complement_transport L (120 + q) w t m (1458 * k + 101)
    (1458 * j + 101) (Nat.lt_add_right _ (by decide : 0 < 120)) hw hm oldHeight mark crest newHeight
  exact relay_of_interval L interval k j x (1 + 3 ^ 24 * (2 ^ t * m)) dominated
    atParent original actualPrice hx paid path (Nat.lt_add_right _ Nat.zero_lt_one) paid' path' transport

#print axioms phase1_relay_of_interval
#print axioms complement_relay_of_interval

end CollatzConjecture.TriplingProfile214Renormalization


namespace CollatzConjecture.TriplingProfile214Renormalization

open TriplingProfile214CompensatedReceiver


theorem phase1_relay {P : Nat → Prop} {V : Nat → Nat}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k q w t m j : Nat) (hw : 0 < w) (hm : 0 < m)
    (dominated : ∀ c, V c ≤ 1769481 * c)
    (atParent : V (144 * k + 10) = 144 * k + 10)
    (below : TriplingAgreementBelowWith V P (144 * k + 10))
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ (120 + q) * w)
    (mark : (3 ^ (120 + q) * w) % 4 = 1)
    (crest : 3 ^ (66 + t) * m + 14914901 = 2 ^ 27 * (2 ^ (120 + q) * w))
    (helperProfile : 27 * (72 * j + 5) + 1 = 4 * 2 ^ (66 + t) * m)
    (actualPrice : V (144 * j + 10) < 144 * k + 10) :
    P (144 * k + 10) ↔ P (1296 * k + 89) := by
  exact phase1_relay_of_interval (ordinary_of_shortcut_invariant hp)
    (fun C x px fee gates => TriplingClockTwoNineVerified.interval
      (V := fun z => z) hp (fun _ _ _ => le_rfl) gates px fee)
    k q w t m j hw hm dominated atParent below profile mark crest helperProfile actualPrice


theorem canonical_phase1_relay {V : Nat → Nat}
    (k q w t m j : Nat) (hw : 0 < w) (hm : 0 < m)
    (dominated : ∀ c, V c ≤ 1769481 * c)
    (atParent : V (144 * k + 10) = 144 * k + 10)
    (below : TriplingAgreementBelowWith V ReachesOne (144 * k + 10))
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ (120 + q) * w)
    (mark : (3 ^ (120 + q) * w) % 4 = 1)
    (crest : 3 ^ (66 + t) * m + 14914901 = 2 ^ 27 * (2 ^ (120 + q) * w))
    (helperProfile : 27 * (72 * j + 5) + 1 = 4 * 2 ^ (66 + t) * m)
    (actualPrice : V (144 * j + 10) < 144 * k + 10) :
    ReachesOne (144 * k + 10) ↔ ReachesOne (1296 * k + 89) := by
  exact phase1_relay reachesOne_invariant k q w t m j hw hm dominated atParent below
    profile mark crest helperProfile actualPrice


#print axioms phase1_relay
#print axioms canonical_phase1_relay


theorem complement_relay {P : Nat → Prop} {V : Nat → Nat}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k q w t m j : Nat) (hw : 0 < w) (hm : 0 < m)
    (dominated : ∀ c, V c ≤ 1769481 * c)
    (atParent : V (144 * k + 10) = 144 * k + 10)
    (below : TriplingAgreementBelowWith V P (144 * k + 10))
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ (120 + q) * w)
    (mark : (3 ^ (120 + q) * w) % 4 = 3)
    (crest : 3 ^ (53 + t) * m + 87551 = 2 ^ 17 * (2 ^ (120 + q) * w))
    (helperProfile : 27 * (72 * j + 5) + 1 = 4 * 2 ^ (52 + t) * m)
    (actualPrice : V (144 * j + 10) < 144 * k + 10) :
    P (144 * k + 10) ↔ P (1296 * k + 89) := by
  exact complement_relay_of_interval (ordinary_of_shortcut_invariant hp)
    (fun C x px fee gates => TriplingClockTwoNineVerified.interval
      (V := fun z => z) hp (fun _ _ _ => le_rfl) gates px fee)
    k q w t m j hw hm dominated atParent below profile mark crest helperProfile actualPrice


theorem canonical_complement_relay {V : Nat → Nat}
    (k q w t m j : Nat) (hw : 0 < w) (hm : 0 < m)
    (dominated : ∀ c, V c ≤ 1769481 * c)
    (atParent : V (144 * k + 10) = 144 * k + 10)
    (below : TriplingAgreementBelowWith V ReachesOne (144 * k + 10))
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ (120 + q) * w)
    (mark : (3 ^ (120 + q) * w) % 4 = 3)
    (crest : 3 ^ (53 + t) * m + 87551 = 2 ^ 17 * (2 ^ (120 + q) * w))
    (helperProfile : 27 * (72 * j + 5) + 1 = 4 * 2 ^ (52 + t) * m)
    (actualPrice : V (144 * j + 10) < 144 * k + 10) :
    ReachesOne (144 * k + 10) ↔ ReachesOne (1296 * k + 89) := by
  exact complement_relay reachesOne_invariant k q w t m j hw hm dominated atParent below
    profile mark crest helperProfile actualPrice


#print axioms complement_relay
#print axioms canonical_complement_relay


end CollatzConjecture.TriplingProfile214Renormalization
