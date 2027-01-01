import Collatz.Community.Ledger.TriplingNegativeCutoffTransfer

namespace CollatzConjecture.NegativeFourCutoff
open NegativeCutoffTransfer TriplingAffineRoute TriplingTowerForkRoute
open private plain from Collatz.Community.Ledger.TriplingPairedCycleMerger
open private power_label unit_label from Collatz.Community.Ledger.TriplingNegativeCutoffTransfer
set_option maxHeartbeats 2000000

/-- Root/313's stronger segment: ordinary descent handles the other parity
branches; the odd 3 mod4 branch meets the actual crest-core cutoff. -/
theorem initial_segment4 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low0MinusFiveCompensator.Low0 P)
    (u : ℕ) (negative : SmallerNegative P u) :
    ∀ n, 0<n → n+1<4*u → (P n ↔ P 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn cutoff
    by_cases even : n%2=0
    · have small : n/2<n := by omega
      have positive : 0<n/2 := by omega
      have head : n=2^1*(n/2) := by omega
      rw [head]
      exact (power_label hp 1 (n/2)).trans
        (ih (n/2) small positive (by omega))
    · have odd : n%2=1 := by omega
      by_cases one : n=1
      · subst n; exact Iff.rfl
      · by_cases phase : n%4=1
        · have head : 1+4*(n/4)=n := by omega
          have small : 1+3*(n/4)<n := by omega
          have path := plain hp (1,4) (1,3) (digits "OH") (by decide +kernel) (n/4)
          simp only [value,head] at path
          exact path.trans (ih (1+3*(n/4)) small (by omega) (by omega))
        · have phase3 : n%4=3 := by omega
          obtain ⟨a,b,t,ha,ht,ot,ut,shape,bound⟩ := odd_crest_factor n hn odd
          have a2 : 2≤a := by
            by_contra bad
            have a1 : a=1 := by omega
            rw [a1] at shape
            simp only [pow_one] at shape
            rw [show 2*3^b*t=2*(3^b*t) by ring] at shape
            have po : (3^b*t)%2=1 := by
              simp [Nat.mul_mod,Nat.pow_mod,ot]
            omega
          have p4 : 4≤(2:ℕ)^a := by
            obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le a2
            rw [hd,pow_add]
            have pd : 1≤(2:ℕ)^d := pow_pos (by decide : 0<(2:ℕ)) d
            norm_num
            omega
          have p3 : 1≤(3:ℕ)^b := pow_pos (by decide : 0<(3:ℕ)) b
          have coeff : 4≤2^a*3^b := by nlinarith
          have scaled := Nat.mul_le_mul_right t coeff
          have smallcore : t<u := by omega
          exact label_below_cutoff hp low u negative n
            ⟨0,n,a,b,t,by simp,hn,odd,ha,shape,ht,ot,ut,smallcore⟩

/-- The one-step scaling comparison now needs only smaller negative states. -/
theorem d1_from_smaller_negative {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low0MinusFiveCompensator.Low0 P)
    (u : ℕ) (hu : 1<u) (ou : u%2=1) (uu : u%3≠0)
    (negative : SmallerNegative P u) : (R P u ↔ P (3*u)) := by
  have first := boundary_label hp low u hu ou uu negative
  have second := initial_segment4 hp low u negative (3*u) (by omega) (by omega)
  exact first.trans second.symm

/-- The actual P-scaling statement, retaining the same strict negative cutoff. -/
theorem scaling_from_smaller_negative {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low0MinusFiveCompensator.Low0 P)
    (u : ℕ) (hu : 1<u) (ou : u%2=1) (uu : u%3≠0)
    (negative : SmallerNegative P u) : P (3*u) ↔ P u := by
  have d := d1_from_smaller_negative hp low u hu ou uu negative
  exact d.symm.trans (unit_label hp low u (by omega) uu).symm

#print axioms initial_segment4
#print axioms d1_from_smaller_negative
#print axioms scaling_from_smaller_negative
end CollatzConjecture.NegativeFourCutoff
