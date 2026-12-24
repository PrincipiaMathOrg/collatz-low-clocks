import Collatz.Community.Ledger.Row314TowerZero

namespace CollatzConjecture.Row314TernarySpan
open Row314CriticalTransfer (Inv)
open Row314PositiveFloor (Pool at_center descend)
open Row314CriticalOriginal (old L)
open Row314CostedPointed (K)
open Row314TowerZero (cap_live cap_one zero_line)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open private tariff from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

set_option maxHeartbeats 51000000
set_option maxRecDepth 98000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {R c w j : ℕ}

theorem high_cap (row : c%9216=2674) : old c ≤ K*(2^807*c) := by
  have live : Live c := by
    refine ⟨Or.inr (Or.inr ⟨c/288,by omega,?_⟩),Or.inr (by omega)⟩
    rintro (a|a|⟨g,v,e,-⟩)
    · omega
    · omega
    · have dv : 4^5 ∣ 4^(g+11)*v :=
        dvd_mul_of_dvd_left (Nat.pow_dvd_pow 4 (by omega)) _
      omega
  exact cap_live live (by omega) ((tariff.bounded c).trans
    (by decide +kernel : Row314TariffBottom.ceiling Row314FootRank.high ≤ 2^807)) (Nat.two_pow_pos _)

/-- Two successive clocks on the same center change the positive phase by one. -/
theorem adjacent (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (reserve : K*(2^856*w) ≤ R) (u : ℕ) (le : u ≤ 3^4*w) :
    P (1+3^17*u) ↔ P (1+3^18*u) := by
  have paid (b : ℕ) (r : b%9216=2674) (small : b < 2^49*w) : Q P b := by
    apply pool b (by omega) (by omega)
    refine (high_cap r).trans_lt (lt_of_lt_of_le ?_ reserve)
    apply Nat.mul_lt_mul_of_pos_left _ (show 0 < K from Nat.succ_pos _)
    rw [show 856=807+49 by decide,pow_add,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos _)
  have a := at_center inv (9*u) 11890 38 1 15 2 16 (by decide +kernel)
    (paid (11890+2^38*(9*u)) (by norm_num <;> omega) (by norm_num at le ⊢ <;> omega))
  have b := at_center inv (9*u) 11890 39 2 16 1 16 (by decide +kernel)
    (paid (11890+2^39*(9*u)) (by norm_num <;> omega) (by norm_num at le ⊢ <;> omega))
  rw [show 3^15*(9*u)=3^17*u by ring,show 3^16*(9*u)=3^18*u by ring] at a
  rw [show 3^16*(9*u)=3^18*u by ring] at b
  exact a.trans b

theorem by_two (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (reserve : K*(2^856*w) ≤ R) (u : ℕ) (le : u ≤ 3^42*w) :
    P (1+3^22*u) ↔ P (1+3^24*u) := by
  have ok : Q P (1810+2^46*(9*u)) := by
    apply pool _ (by omega) (by norm_num <;> omega)
    refine (cap_one (c:=1810+2^46*(9*u)) (by norm_num <;> omega)).trans_lt (lt_of_lt_of_le ?_ reserve)
    apply Nat.mul_lt_mul_of_pos_left _ (show 0 < K from Nat.succ_pos _)
    rw [show 856=576+280 by decide,pow_add,Nat.mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
    norm_num at le ⊢
    omega
  have a := at_center inv (9*u) 1810 46 1 22 1 20 (by decide +kernel) ok
  rw [show 3^22*(9*u)=3^24*u by ring,show 3^20*(9*u)=3^22*u by ring] at a
  exact a.symm

theorem rise (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (reserve : K*(2^856*w) ≤ R) (lo : 17 ≤ j) (hi : j < 65) :
    ∃ k, j < k ∧ k ≤ 66 ∧ (P (1+3^j*w) ↔ P (1+3^k*w)) := by
  by_cases b : 22 ≤ j
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le b
    refine ⟨24+d,by omega,by omega,?_⟩
    rw [pow_add 3 22,pow_add 3 24,Nat.mul_assoc,Nat.mul_assoc (3^24)]
    exact by_two inv pool wp reserve _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
  refine ⟨18+d,by omega,by omega,?_⟩
  rw [pow_add 3 17,pow_add 3 18,Nat.mul_assoc,Nat.mul_assoc (3^18)]
  exact adjacent inv pool wp reserve _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem bounded (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (reserve : K*(2^856*w) ≤ R) (lo : 17 ≤ j) (hi : j ≤ 66) :
    P (1+3^j*w) ↔ P (1+3^65*w) := by
  suffices solve : ∀ h i, 17 ≤ i → i ≤ 66 → 65-i ≤ h →
      (P (1+3^i*w) ↔ P (1+3^65*w)) from solve 65 j lo hi (by omega)
  have finish (i : ℕ) (a : 65 ≤ i) (b : i ≤ 66) :
      P (1+3^i*w) ↔ P (1+3^65*w) := by
    refine (descend inv pool wp a ?_).1
    apply le_trans _ reserve
    rw [←Nat.mul_assoc L,←Nat.mul_assoc K]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left L
      (Nat.pow_le_pow_right (by decide : 0 < 3) b)).trans (by decide +kernel))
  intro h
  induction h with
  | zero =>
    intro i a b e
    exact finish i (by omega) b
  | succ h ih =>
    intro i a b e
    by_cases f : 65 ≤ i
    · exact finish i f b
    obtain ⟨k,p,q,z⟩ := rise inv pool wp reserve a (by omega)
    exact z.trans (ih k (by omega) q (by omega))

theorem plus (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (reserve : K*(2^856*w) ≤ R) (lo : 17 ≤ j) (room : L*(3^j*w) ≤ R) :
    P (1+3^j*w) ↔ P (1+3^65*w) := by
  rcases le_total j 65 with small|large
  · exact bounded inv pool wp reserve lo (by omega)
  exact (descend inv pool wp large room).1

theorem odd_arm (inv : Inv P) (odd : w%2=1) (i : ℕ) :
    P (3^i*w) ↔ P (1+3^(i+1)*w) := by
  have u : (3^i*w)%2=1 := by
    rw [Nat.mul_mod,Nat.pow_mod,odd,show 3%2=1 by decide]
    simp
  have e := inv (3^i*w)
  rw [OneFamilyRetainedSource.step_odd u] at e
  have f := zero_line inv 1 ((3*(3^i*w)+1)/2)
  rw [show 2^1*((3*(3^i*w)+1)/2)=1+3*(3^i*w) by norm_num <;> omega] at f
  rw [pow_succ',Nat.mul_assoc]
  exact e.trans f.symm

theorem stable (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (reserve : K*(2^856*w) ≤ R) (lo : 16 ≤ j) (room : L*(3^(j+1)*w) ≤ R) :
    P (3^j*w) ↔ P (3^16*w) := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases odd : w%2=1
    · have a := (odd_arm inv odd j).trans (plus inv pool wp reserve (by omega : 17 ≤ j+1) room)
      exact a.trans ((odd_arm inv odd 16).trans
        (bounded inv pool wp reserve (by decide : 17 ≤ 17) (by decide))).symm
    obtain ⟨v,h⟩ : ∃ v, w=2*v := ⟨w/2,by omega⟩
    have small : v < w := by omega
    have prior := ih v small (by omega) ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small.le)).trans reserve)
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small.le)).trans room)
    rw [h,Nat.mul_left_comm (3^j) 2,Nat.mul_left_comm (3^16) 2]
    exact (zero_line inv 1 (3^j*v)).trans (prior.trans (zero_line inv 1 (3^16*v)).symm)

#print axioms high_cap
#print axioms adjacent
#print axioms by_two
#print axioms rise
#print axioms bounded
#print axioms plus
#print axioms odd_arm
#print axioms stable
end CollatzConjecture.Row314TernarySpan
