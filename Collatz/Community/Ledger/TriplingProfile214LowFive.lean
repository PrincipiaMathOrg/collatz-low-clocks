import Collatz.Community.Ledger.TriplingProfile214RepeatedReceiver
import Collatz.Community.Ledger.TriplingProfile214CompensatedResidue



namespace CollatzConjecture.TriplingProfile214LowFive

open TriplingProfile214CompensatedReceiver

variable {P : Nat → Prop}

/-- Exact ternary valuation five, stated with its positive unit quotient. -/
def ExactFive (J m : Nat) : Prop := J = 243 * m ∧ m % 3 ≠ 0

theorem ternary_unit_positive (m : Nat) (unit : m % 3 ≠ 0) : 0 < m := by omega

theorem even_sub_one_odd (Q : Nat) (hq : 0 < Q) (he : Q % 2 = 0) :
    (Q - 1) % 2 = 1 := by omega

theorem exact_five_positive {J m : Nat} (h : ExactFive J m) : 0 < m ∧ 0 < J := by
  obtain ⟨he, hu⟩ := h
  omega

theorem exact_five_divisibility {J m : Nat} (h : ExactFive J m) :
    3 ^ 5 ∣ J ∧ ¬3 ^ 6 ∣ J := by
  obtain ⟨he, hu⟩ := h
  constructor
  · exact ⟨m, by simpa only [show (3 : Nat) ^ 5 = 243 by decide] using he⟩
  · rintro ⟨a, ha⟩
    have hp : (3 : Nat) ^ 6 = 729 := by decide
    rw [hp, he] at ha
    have hm : m = 3 * a := by omega
    omega

theorem phase1_exact_five (Q m : Nat)
    (crest : 243 * m + 14914901 = 2 ^ 27 * Q) (unit : m % 3 ≠ 0) :
    ExactFive (2 ^ 27 * Q - 14914901) m := by
  constructor
  · omega
  · exact unit

theorem complement_exact_five (Q m : Nat)
    (crest : 243 * m + 87551 = 2 ^ 17 * Q) (unit : m % 3 ≠ 0) :
    ExactFive (2 ^ 17 * Q - 87551) m := by
  constructor
  · omega
  · exact unit

theorem phase1_transport_five (L : OrdinaryLaws P) (h w v m : Nat)
    (hw : 0 < w) (hm : 0 < m)
    (height : v + 1 = 3 * 2 ^ h * w) (phase : (3 ^ h * w) % 4 = 1)
    (crest : 243 * m + 14914901 = 2 ^ 27 * (2 ^ h * w)) :
    P v ↔ P (96 * m - 1) := by
  let y := achain 6 (2 * v + 1)
  have hy : y + 2731 = 24576 * (2 ^ h * w) :=
    b14_chain_coordinate _ v (by nlinarith only [height])
  have matchEq : 3 ^ 5 * (3 * m) = 2 ^ 14 * y + 1 := by
    nlinarith only [hy, crest]
  have hb : 2 ^ 5 * (3 * m) - 1 = 96 * m - 1 := by congr 1; ring
  have newPath : P (96 * m - 1) ↔ P y := by
    rw [← hb]
    exact inverse_block L 5 14 (3 * m) y (by omega) matchEq
  have chain : P y ↔ P (2 * v + 1) := achain_label L 6 _ (by clear * - v; omega)
  exact (chain.trans (actual_companion L h w v hw height phase)).symm.trans newPath.symm

theorem power_even (h w : Nat) (hh : 0 < h) : (2 ^ h * w) % 2 = 0 := by
  have hd : 2 ∣ 2 ^ h := by simpa using Nat.pow_dvd_pow 2 hh
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd w)

theorem complement_transport_five (L : OrdinaryLaws P) (h w v m : Nat)
    (hh : 0 < h) (hw : 0 < w) (hm : 0 < m)
    (height : v + 1 = 3 * 2 ^ h * w) (phase : (3 ^ h * w) % 4 = 3)
    (crest : 243 * m + 87551 = 2 ^ 17 * (2 ^ h * w)) :
    P v ↔ P (48 * m - 1) := by
  let Q := 2 ^ h * w
  let y := achain 4 (Q - 1)
  have hQ : 0 < Q := Nat.mul_pos (pow_pos (by decide) _) hw
  have hc := achain_closed 4 (Q - 1)
  norm_num only [Nat.reducePow] at hc
  have hs := Nat.sub_add_cancel hQ
  have hy : y + 171 = 256 * Q := by nlinarith only [hc, hs]
  have matchEq : 3 ^ 4 * (3 * m) = 2 ^ 9 * y + 1 := by
    change 243 * m + 87551 = 2 ^ 17 * Q at crest
    nlinarith only [hy, crest]
  have hb : 2 ^ 4 * (3 * m) - 1 = 48 * m - 1 := by congr 1; ring
  have newPath : P (48 * m - 1) ↔ P y := by
    rw [← hb]
    exact inverse_block L 4 9 (3 * m) y (by omega) matchEq
  have hmod : Q % 2 = 0 := power_even h w hh
  have oddSeed : (Q - 1) % 2 = 1 := even_sub_one_odd Q hQ hmod
  have chain : P y ↔ P (Q - 1) := achain_label L 4 _ oddSeed
  exact (chain.trans (complementary_label L h w v hw height phase)).symm.trans newPath.symm

theorem gate_normal_form (L : OrdinaryLaws P) (k target : Nat)
    (transport : P (1458 * k + 101) ↔ P target) :
    (P (144 * k + 10) ↔ P (1296 * k + 89)) ↔ (P (72 * k + 5) ↔ P target) := by
  have lower : P (144 * k + 10) ↔ P (72 * k + 5) := by
    convert L.even (72 * k + 5) using 2 <;> ring
  have upper := (profile_upper L k).trans transport
  constructor
  · intro gate
    exact lower.symm.trans (gate.trans upper)
  · intro targetGate
    exact lower.trans (targetGate.trans upper.symm)

theorem phase1_low_five_normal_form (L : OrdinaryLaws P) (k h w m : Nat)
    (hw : 0 < w) (unit : m % 3 ≠ 0)
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ h * w)
    (phase : (3 ^ h * w) % 4 = 1)
    (crest : 243 * m + 14914901 = 2 ^ 27 * (2 ^ h * w)) :
    (P (144 * k + 10) ↔ P (1296 * k + 89)) ↔ (P (72 * k + 5) ↔ P (96 * m - 1)) := by
  have hm : 0 < m := ternary_unit_positive m unit
  have height : (1458 * k + 101) + 1 = 3 * 2 ^ h * w := by nlinarith only [profile]
  exact gate_normal_form L k _ (phase1_transport_five L h w _ m hw hm height phase crest)

theorem complement_low_five_normal_form (L : OrdinaryLaws P) (k h w m : Nat)
    (hh : 0 < h) (hw : 0 < w) (unit : m % 3 ≠ 0)
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ h * w)
    (phase : (3 ^ h * w) % 4 = 3)
    (crest : 243 * m + 87551 = 2 ^ 17 * (2 ^ h * w)) :
    (P (144 * k + 10) ↔ P (1296 * k + 89)) ↔ (P (72 * k + 5) ↔ P (48 * m - 1)) := by
  have hm : 0 < m := ternary_unit_positive m unit
  have height : (1458 * k + 101) + 1 = 3 * 2 ^ h * w := by nlinarith only [profile]
  exact gate_normal_form L k _ (complement_transport_five L h w _ m hh hw hm height phase crest)

#print axioms exact_five_divisibility
#print axioms phase1_low_five_normal_form
#print axioms complement_low_five_normal_form

end CollatzConjecture.TriplingProfile214LowFive


namespace CollatzConjecture.TriplingProfile214LowFive

theorem physical_cofactor_floor (k Q : Nat)
    (profile : 27 * (72 * k + 5) + 1 = 4 * Q) : 34 ≤ Q := by omega

theorem phase1_half_expansion (Q m : Nat) (hq : 3 ≤ Q)
    (crest : 243 * m + 14914901 = 2 ^ 27 * Q) : 2 ^ 23 * Q < 16 * m := by
  norm_num only [Nat.reducePow] at crest ⊢
  nlinarith only [crest, hq]

theorem phase1_expands (Q m : Nat) (hq : 3 ≤ Q)
    (crest : 243 * m + 14914901 = 2 ^ 27 * Q) : Q < 16 * m ∧ Q < 32 * m := by
  have hs := phase1_half_expansion Q m hq crest
  norm_num only [Nat.reducePow] at hs
  omega

theorem complement_half_expansion (Q m : Nat) (hq : 0 < Q)
    (crest : 243 * m + 87551 = 2 ^ 17 * Q) : Q < 8 * m := by
  norm_num only [Nat.reducePow] at crest
  nlinarith only [crest, hq]

theorem complement_expands (Q m : Nat) (hq : 0 < Q)
    (crest : 243 * m + 87551 = 2 ^ 17 * Q) : Q < 8 * m ∧ Q < 16 * m := by
  have hs := complement_half_expansion Q m hq crest
  omega

theorem physical_parent_increases (B B' Q Q' : Nat)
    (parent : 27 * B + 2 = 8 * Q) (helper : 27 * B' + 2 = 8 * Q')
    (growth : Q < Q') : B < B' := by omega

theorem no_earlier_rank_price {V : Nat → Nat} (B B' : Nat)
    (floor : ∀ n, n ≤ V n) (atParent : V B = B) (growth : B < B') :
    ¬V B' < V B := by
  rw [atParent]
  have hn := floor B'
  omega

theorem no_expanding_physical_helper {V : Nat → Nat} (k j Q Q' : Nat)
    (profile : 27 * (72 * k + 5) + 1 = 4 * Q)
    (helperProfile : 27 * (72 * j + 5) + 1 = 4 * Q')
    (growth : Q < Q') (floor : ∀ n, n ≤ V n)
    (atParent : V (144 * k + 10) = 144 * k + 10) :
    ¬V (144 * j + 10) < V (144 * k + 10) := by
  have parent : 27 * (144 * k + 10) + 2 = 8 * Q := by nlinarith only [profile]
  have helper : 27 * (144 * j + 10) + 2 = 8 * Q' := by nlinarith only [helperProfile]
  exact no_earlier_rank_price _ _ floor atParent (physical_parent_increases _ _ _ _ parent helper growth)

theorem phase1_direct_not_admitted (m : Nat) (unitDigit : m % 3 = 1) :
    (32 * m) % 243 ≠ 34 := by omega

theorem phase1_half_not_admitted (m : Nat) (unitDigit : m % 3 = 2) :
    (16 * m) % 243 ≠ 34 := by omega

theorem complement_direct_not_admitted (m : Nat) (unitDigit : m % 3 = 2) :
    (16 * m) % 243 ≠ 34 := by omega

theorem complement_half_not_admitted (m : Nat) (unitDigit : m % 3 = 1) :
    (8 * m) % 243 ≠ 34 := by omega

theorem phase1_two_admissions_impossible (m : Nat) :
    ¬((32 * m) % 243 = 34 ∧ (16 * m) % 243 = 34) := by omega

theorem complement_two_admissions_impossible (m : Nat) :
    ¬((16 * m) % 243 = 34 ∧ (8 * m) % 243 = 34) := by omega

theorem phase1_unit_digit (Q m : Nat)
    (crest : 243 * m + 14914901 = 2 ^ 27 * Q) :
    (Q % 729 = 34 → m % 3 = 1) ∧ (Q % 729 = 277 → m % 3 = 0) ∧
      (Q % 729 = 520 → m % 3 = 2) := by
  norm_num only [Nat.reducePow] at crest
  omega

theorem complement_unit_digit (Q m : Nat)
    (crest : 243 * m + 87551 = 2 ^ 17 * Q) :
    (Q % 729 = 34 → m % 3 = 0) ∧ (Q % 729 = 277 → m % 3 = 2) ∧
      (Q % 729 = 520 → m % 3 = 1) := by
  norm_num only [Nat.reducePow] at crest
  omega

#print axioms phase1_expands
#print axioms complement_expands
#print axioms no_earlier_rank_price
#print axioms phase1_unit_digit
#print axioms complement_unit_digit

end CollatzConjecture.TriplingProfile214LowFive


namespace CollatzConjecture.TriplingProfile214LowFive

theorem shared_seed_identity (Q J₁ J₂ : Nat)
    (first : J₁ + 14914901 = 2 ^ 27 * Q)
    (second : J₂ + 87551 = 2 ^ 17 * Q) :
    J₁ = 1024 * J₂ + 243 * 307561 := by
  norm_num only [Nat.reducePow] at first second
  nlinarith only [first, second]

theorem shared_low_digit (k J₁ J₂ : Nat)
    (first : J₁ + 14914901 = 2 ^ 27 * (34 + 486 * k))
    (second : J₂ + 87551 = 2 ^ 17 * (34 + 486 * k)) :
    J₁ % 729 = 243 * ((k + 1) % 3) ∧ J₂ % 729 = 243 * (k % 3) := by
  norm_num only [Nat.reducePow] at first second
  omega

theorem exact_five_of_remainder (J : Nat) (h : J % 729 = 243 ∨ J % 729 = 486) :
    ExactFive J (J / 243) := by
  constructor <;> omega

theorem exact_five_remainder {J m : Nat} (h : ExactFive J m) :
    J % 729 = 243 ∨ J % 729 = 486 := by
  obtain ⟨he, hu⟩ := h
  omega

theorem at_least_one_exact_five (k J₁ J₂ : Nat)
    (first : J₁ + 14914901 = 2 ^ 27 * (34 + 486 * k))
    (second : J₂ + 87551 = 2 ^ 17 * (34 + 486 * k)) :
    ExactFive J₁ (J₁ / 243) ∨ ExactFive J₂ (J₂ / 243) := by
  obtain ⟨h1, h2⟩ := shared_low_digit k J₁ J₂ first second
  have split : (J₁ % 729 = 243 ∨ J₁ % 729 = 486) ∨
      (J₂ % 729 = 243 ∨ J₂ % 729 = 486) := by omega
  exact split.imp (exact_five_of_remainder J₁) (exact_five_of_remainder J₂)

theorem both_exact_five_iff (k J₁ J₂ : Nat)
    (first : J₁ + 14914901 = 2 ^ 27 * (34 + 486 * k))
    (second : J₂ + 87551 = 2 ^ 17 * (34 + 486 * k)) :
    (ExactFive J₁ (J₁ / 243) ∧ ExactFive J₂ (J₂ / 243)) ↔ k % 3 = 1 := by
  obtain ⟨h1, h2⟩ := shared_low_digit k J₁ J₂ first second
  constructor
  · rintro ⟨f1, f2⟩
    have r1 := exact_five_remainder f1
    have r2 := exact_five_remainder f2
    omega
  · intro hk
    constructor
    · apply exact_five_of_remainder J₁
      omega
    · apply exact_five_of_remainder J₂
      omega

#print axioms shared_seed_identity
#print axioms at_least_one_exact_five
#print axioms both_exact_five_iff

end CollatzConjecture.TriplingProfile214LowFive


namespace CollatzConjecture.TriplingProfile214LowFive

theorem physical_height_positive (k h w : Nat)
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ h * w)
    (phase : (3 ^ h * w) % 4 = 1 ∨ (3 ^ h * w) % 4 = 3) : 0 < h := by
  by_contra! no
  have he : h = 0 := by omega
  subst h
  norm_num only [pow_zero, Nat.one_mul] at profile phase
  omega

#print axioms physical_height_positive

end CollatzConjecture.TriplingProfile214LowFive


namespace CollatzConjecture.TriplingProfile214LowFive

open TriplingProfile214CompensatedReceiver

theorem ordinary_of_hp {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) : OrdinaryLaws P := by
  constructor
  · intro k
    have he : shortcutStep (2 * k) = k := by
      unfold shortcutStep
      rw [ite_eq_left (by rw [Nat.even_iff]; omega)]
      omega
    simpa only [he] using hp (2 * k)
  · intro k
    have ho : shortcutStep (2 * k + 1) = 3 * k + 2 := by
      unfold shortcutStep
      rw [ite_eq_right (by rw [Nat.even_iff]; omega)]
      omega
    simpa only [ho] using hp (2 * k + 1)

theorem reachesOne_invariant (n : Nat) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
  rw [reachesOne_iff_shortcut n, reachesOne_iff_shortcut (shortcutStep n)]
  constructor
  · rintro ⟨k, h⟩
    cases k with
    | zero =>
      have hn : n = 1 := h
      subst n
      exact ⟨1, by norm_num [shortcutStep]⟩
    | succ k => exact ⟨k, by simpa only [Function.iterate_succ_apply] using h⟩
  · rintro ⟨k, h⟩
    exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using h⟩


theorem phase1_normal_form {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k h w m : Nat) (hw : 0 < w) (unit : m % 3 ≠ 0)
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ h * w)
    (phase : (3 ^ h * w) % 4 = 1)
    (crest : 243 * m + 14914901 = 2 ^ 27 * (2 ^ h * w)) :
    (P (144 * k + 10) ↔ P (1296 * k + 89)) ↔
      (P (72 * k + 5) ↔ P (96 * m - 1)) := by
  exact phase1_low_five_normal_form (ordinary_of_hp hp) k h w m hw unit profile phase crest


theorem canonical_phase1_normal_form
    (k h w m : Nat) (hw : 0 < w) (unit : m % 3 ≠ 0)
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ h * w)
    (phase : (3 ^ h * w) % 4 = 1)
    (crest : 243 * m + 14914901 = 2 ^ 27 * (2 ^ h * w)) :
    (ReachesOne (144 * k + 10) ↔ ReachesOne (1296 * k + 89)) ↔
      (ReachesOne (72 * k + 5) ↔ ReachesOne (96 * m - 1)) := by
  exact phase1_normal_form reachesOne_invariant k h w m hw unit profile phase crest


#print axioms phase1_normal_form
#print axioms canonical_phase1_normal_form


theorem complement_normal_form {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k h w m : Nat) (hw : 0 < w) (unit : m % 3 ≠ 0)
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ h * w)
    (phase : (3 ^ h * w) % 4 = 3)
    (crest : 243 * m + 87551 = 2 ^ 17 * (2 ^ h * w)) :
    (P (144 * k + 10) ↔ P (1296 * k + 89)) ↔
      (P (72 * k + 5) ↔ P (48 * m - 1)) := by
  exact complement_low_five_normal_form (ordinary_of_hp hp) k h w m
    (physical_height_positive k h w profile (Or.inr phase)) hw unit profile phase crest


theorem canonical_complement_normal_form
    (k h w m : Nat) (hw : 0 < w) (unit : m % 3 ≠ 0)
    (profile : 27 * (72 * k + 5) + 1 = 4 * 2 ^ h * w)
    (phase : (3 ^ h * w) % 4 = 3)
    (crest : 243 * m + 87551 = 2 ^ 17 * (2 ^ h * w)) :
    (ReachesOne (144 * k + 10) ↔ ReachesOne (1296 * k + 89)) ↔
      (ReachesOne (72 * k + 5) ↔ ReachesOne (48 * m - 1)) := by
  exact complement_normal_form reachesOne_invariant k h w m hw unit profile phase crest


#print axioms complement_normal_form
#print axioms canonical_complement_normal_form


end CollatzConjecture.TriplingProfile214LowFive
