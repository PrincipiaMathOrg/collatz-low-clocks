import Collatz.Community.Ledger.PreparedMersenneClockSync

namespace CollatzConjecture.PreparedDyadicPhases
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

private theorem pow_even (m : ℕ) : (2:ℕ)^(m+1)=2*2^m := by
  rw [pow_succ]
  ring

/-- Lifting the order of any base with exact 2-adic valuation three
of its difference from one. -/
theorem dyadic_power (A z : ℕ) (hA : A=1+8*z) (hz : z%2=1) (m : ℕ) :
    ∃ w : ℕ, w%2=1 ∧ A^(2^m)=1+2^(m+3)*w := by
  induction m with
  | zero => exact ⟨z,hz,by simpa using hA⟩
  | succ m ih =>
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨w+2^(m+2)*w*w,?_,?_⟩
    · have h : (2:ℕ)^(m+2)*w*w=2*(2^(m+1)*w*w) := by
        rw [show m+2=m+1+1 by omega,pow_even]
        ring
      rw [h]
      omega
    · rw [pow_succ (2:ℕ) m,pow_mul,he]
      rw [show m+1+3=(m+3)+1 by omega,pow_even]
      rw [show m+3=(m+2)+1 by omega,pow_even]
      ring

/-- Exact least-residue phase lifting for X*A^t=c mod 2^(m+3).
This proof is constructive at each dyadic lift (the low bit of the
current quotient decides whether to add 2^m). -/
theorem phase_base (A z X c w0 : ℕ) (hA : A=1+8*z) (hz : z%2=1)
    (hX : X=c+8*w0) (hc : c%2=1) (m : ℕ) :
    ∃ r w : ℕ, r<2^m ∧ X*A^r=c+2^(m+3)*w := by
  induction m with
  | zero => exact ⟨0,w0,by decide,by simpa using hX⟩
  | succ m ih =>
    obtain ⟨r,w,hr,he⟩ := ih
    obtain ⟨v,hv,hp⟩ := dyadic_power A z hA hz m
    have hs : (2:ℕ)^(m+1)=2*2^m := pow_even m
    have hM : (2:ℕ)^(m+1+3)=2*2^(m+3) := by
      rw [show m+1+3=(m+3)+1 by omega,pow_even]
    by_cases hw : w%2=0
    · refine ⟨r,w/2,by rw [hs];omega,?_⟩
      rw [he,hM]
      have hq : w=2*(w/2) := by omega
      conv_lhs => rw [hq]
      ring
    · have hw' : w%2=1 := by omega
      let W := w+(c+2^(m+3)*w)*v
      have hpar : (c+2^(m+3)*w)%2=1 := by
        rw [show m+3=(m+2)+1 by omega,pow_even]
        have e : (2*2^(m+2))*w=2*(2^(m+2)*w) := by ring
        rw [e]
        omega
      have hW : W%2=0 := by
        dsimp only [W]
        rw [Nat.add_mod,hw',Nat.mul_mod,hpar,hv]
      refine ⟨r+2^m,W/2,by rw [hs];omega,?_⟩
      rw [pow_add,←mul_assoc,he,hp,hM]
      have eqW : W=2*(W/2) := by omega
      calc
        _ = c+2^(m+3)*W := by dsimp [W];ring
        _ = _ := by
          conv_lhs => rw [eqW]
          ring

private theorem periodic_power (A P M z : ℕ) (h : A^P=1+M*z) (v : ℕ) :
    ∃ w : ℕ, A^(P*v)=1+M*w := by
  induction v with
  | zero => exact ⟨0,by simp⟩
  | succ v ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w+z+M*w*z,?_⟩
    rw [Nat.mul_succ,pow_add,hw,h]
    ring

/-- The entire dyadic progression has the desired affine shape. -/
theorem phase_progression (A z X c w0 : ℕ) (hA : A=1+8*z) (hz : z%2=1)
    (hX : X=c+8*w0) (hc : c%2=1) (m : ℕ) :
    ∃ r : ℕ, r<2^m ∧ ∀ v : ℕ, ∃ w : ℕ,
      X*A^(r+2^m*v)=c+2^(m+3)*w := by
  obtain ⟨r,w,hr,he⟩ := phase_base A z X c w0 hA hz hX hc m
  obtain ⟨u,_,hp⟩ := dyadic_power A z hA hz m
  refine ⟨r,hr,?_⟩
  intro v
  obtain ⟨z',hz'⟩ := periodic_power A (2^m) (2^(m+3)) u hp v
  refine ⟨w+(c+2^(m+3)*w)*z',?_⟩
  rw [pow_add,←mul_assoc,he,hz']
  ring

/-- The upper preparation has the E,O,even... phase on a whole
dyadic grade cylinder, of precision m+3 and period 2^m. -/
theorem upper_phase (m : ℕ) :
    ∃ r : ℕ, r<2^m ∧ ∀ v : ℕ, ∃ w : ℕ,
      (3:ℕ)^(518+42*(r+2^m*v))=49+2^(m+3)*w := by
  obtain ⟨r,hr,hp⟩ := phase_progression (9^21) ((9^21-1)/8)
    (9^259) 49 ((9^259-49)/8) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) m
  refine ⟨r,hr,?_⟩
  intro v
  obtain ⟨w,hw⟩ := hp v
  refine ⟨w,?_⟩
  rw [show 518+42*(r+2^m*v)=2*259+2*21*(r+2^m*v) by ring,
    pow_add,pow_mul (3:ℕ) 2 259,pow_mul (3:ℕ) (2*21) _,
    pow_mul (3:ℕ) 2 21]
  exact hw

/-- The lower preparation has an all-even phase on a whole dyadic
grade cylinder, at the same precision and period. -/
theorem lower_phase (m : ℕ) :
    ∃ r : ℕ, r<2^m ∧ ∀ v : ℕ, ∃ w : ℕ,
      (3:ℕ)^(808+66*(r+2^m*v))=1+2^(m+3)*w := by
  obtain ⟨r,hr,hp⟩ := phase_progression (9^33) ((9^33-1)/8)
    (9^404) 1 ((9^404-1)/8) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) m
  refine ⟨r,hr,?_⟩
  intro v
  obtain ⟨w,hw⟩ := hp v
  refine ⟨w,?_⟩
  rw [show 808+66*(r+2^m*v)=2*404+2*33*(r+2^m*v) by ring,
    pow_add,pow_mul (3:ℕ) 2 404,pow_mul (3:ℕ) (2*33) _,
    pow_mul (3:ℕ) 2 33]
  exact hw

#print axioms dyadic_power
#print axioms phase_base
#print axioms phase_progression
#print axioms upper_phase
#print axioms lower_phase
end CollatzConjecture.PreparedDyadicPhases
