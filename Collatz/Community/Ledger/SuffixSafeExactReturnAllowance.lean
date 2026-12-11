import Collatz.Community.Ledger.SuffixSafeBandReturn

namespace CollatzConjecture.SuffixSafeWallet.BandGate
open private safe_join_to_lower from Collatz.Community.Ledger.SuffixSafeBandReturn

/-- Complete smaller-cutoff walks with a fixed length allowance. -/
def cappedWalk (m L : ℕ) : Prop :=
  ∃ p : Walk (2*m) 1, p.safe ∧ p.allBelow (cutoff m) ∧ p.length ≤ L

/-- Ending the search at its first return has precisely the same budget as
searching all the way to 1 while enforcing the smaller price cutoff. -/
theorem firstReturn_iff_capped (R : Reachability) {m L : ℕ} (pos : 0 < m) :
    FirstReturnCost R m L ↔ cappedWalk m L := by
  constructor
  · rintro ⟨v,q,le,cheap,last,budget⟩
    have vp : 0 < v := by
      obtain ⟨w,p,d,_,_⟩ := last
      exact d.end_pos
    obtain ⟨t,ts,tl⟩ := minimizing_walk R vp
    have tb := t.allBelow_mono (Nat.mul_le_mul_left 196609 le) (t.allBelow_of_safe ts)
    refine ⟨join q t,safe_join_to_lower q t cheap le last ts, (allBelow_join _ _ _).mpr ⟨cheap,tb⟩,?_⟩
    simpa only [join_length,tl] using budget
  · rintro ⟨p,safe,below,budget⟩
    obtain ⟨u,v,a,d,t,eq,ac,above,stop⟩ := first_exit m p (by omega) (by omega)
    have all := (allBelow_join a (.cons d t) _).mp (eq ▸ below)
    have dc : d.col.price < cutoff m := all.2.1
    have low : v ≤ m := stop.resolve_left (Nat.not_le_of_lt dc)
    let q : Walk (2*m) v := join a (.cons d (.nil v))
    have split : p=join q t := by dsimp [q]; rw [join_assoc]; exact eq
    have ts := safe_of_join q t (split ▸ safe)
    have td := distance_le R d.end_pos t ts
    refine ⟨v,q,low,(allBelow_join _ _ _).mpr ⟨ac,dc,trivial⟩,⟨u,a,d,rfl,above⟩,?_⟩
    rw [split,join_length] at budget
    omega

/-- Exactly the same constant C works for the gate callback and for the loss
in optimal length caused by imposing the smaller cutoff at 2m. -/
theorem bandReturns_iff_capped (R : Reachability) (C : ℕ) :
    BandReturnBound R C ↔ ∀ m, 0 < m → cappedWalk m (distance R (2*m)+C) := by
  constructor
  · intro callback m pos
    obtain ⟨p,safe,len⟩ := minimizing_walk R (n:=2*m) (by omega)
    obtain ⟨u,v,a,d,t,e,cheap,above,stop⟩ := first_exit m p (by omega) (by omega)
    have upper : d.col.price < cutoff (2*m) := by
      have all := p.allBelow_of_safe safe
      rw [e] at all
      exact ((allBelow_join a (.cons d t) (cutoff (2*m))).mp all).2.1
    by_cases hc : cutoff m ≤ d.col.price
    · have gate : ∃ (B : ℕ) (bp : 0 < B) (sp : TriplingMersenneSupport.S B), d.col=.gate B bp sp := by
        cases h : d.col with
        | ordinary n np => rw [h] at hc; change 196609*m ≤ 0 at hc; omega
        | gate B bp sp => exact ⟨B,bp,sp,rfl⟩
      exact (firstReturn_iff_capped R pos).mp
        (callback m pos u v a d t (e ▸ safe) (e ▸ len) gate hc upper cheap above)
    · have dc : d.col.price < cutoff m := Nat.lt_of_not_ge hc
      have low := stop.resolve_left hc
      have ts := (safe_of_join a (.cons d t) (e ▸ safe)).2.2
      have tc := t.allBelow_mono (Nat.mul_le_mul_left 196609 low) (t.allBelow_of_safe ts)
      have below : p.allBelow (cutoff m) := e.symm ▸ (allBelow_join a (.cons d t) _).mpr ⟨cheap,dc,tc⟩
      exact ⟨p,safe,below,by omega⟩
  · intro full m pos u v p₁ d p₂ hs hl hg hlo hhi hc ha
    exact (firstReturn_iff_capped R pos).mpr (full m pos)

end CollatzConjecture.SuffixSafeWallet.BandGate
