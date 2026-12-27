import Collatz.Community.Ledger.CompatibleCentreEqualSeedNow
import Collatz.Community.Ledger.WeightedCentreCompatibleSeedPhaseNow

namespace CollatzConjecture.WeightedCentreOriginalLiveSeedNow
open Function
open PureIntegerRelayTail (a B)
open WeightedCentrePhysicalPhaseRebaseNow WeightedCentreGradeDigitLiftNow
open CompatibleCentreEqualSeedNow WeightedCentreCompatibleSeedPhaseNow
set_option maxHeartbeats 5000000

/-- For each original coarse t modulo nine, two entire live grade
children of a cofinal balanced physical seed with residual -3.
The explicit common clock is at most 30. Only the pinned nine
compatible packet witnesses are used. -/
theorem original_live_seed (s : ℕ) (hs : s<9) :
    ∃ p k r : ℕ, 8≤p ∧ p≤12 ∧ 18≤k ∧ k≤28 ∧ r%9=s ∧
      ∃ P : Phase (p-2) (k+2) (fun v=>B (r+3^(p-2)*v))
        (fun v=>9*B (r+3^(p-2)*v)-1),
      (∀ v, P.y v=P.x v+3) ∧
      ∃ b1 b2 : Fin 3, b1≠b2 ∧
        (∀ v, P.x (b1.val+3*v)%3=1 ∧ P.y (b1.val+3*v)%3=1) ∧
        (∀ v, P.x (b2.val+3*v)%3=2 ∧ P.y (b2.val+3*v)%3=2) := by
  obtain ⟨L,U,k,A,p,hk,hk',hp,hp',_,_,hc,hl,hu,hr,coarse⟩ :=
    mod_nine_equal_seed s hs
  obtain ⟨r,hr',P,hP⟩ := seed_cofinal L U k A p s hs hc hl hu (by omega) hr coarse
  obtain ⟨j1,hj1,ph1⟩ := quotient_lift (p-2) 1 P.w P.c P.x P.wunit P.affineX 1
  obtain ⟨j2,hj2,ph2⟩ := quotient_lift (p-2) 1 P.w P.c P.x P.wunit P.affineX 2
  let b1 : Fin 3 := ⟨j1,by simpa only [pow_one] using hj1⟩
  let b2 : Fin 3 := ⟨j2,by simpa only [pow_one] using hj2⟩
  have h1 (v : ℕ) : P.x (j1+3*v)%3=1 := by
    have h := ph1 v
    change P.x (j1+3^1*v)%3^1=1%3^1 at h
    simpa only [pow_one,show (1:ℕ)%3=1 by decide] using h
  have h2 (v : ℕ) : P.x (j2+3*v)%3=2 := by
    have h := ph2 v
    change P.x (j2+3^1*v)%3^1=2%3^1 at h
    simpa only [pow_one,show (2:ℕ)%3=2 by decide] using h
  refine ⟨p,k,r,hp,hp',hk,hk',hr',P,hP,b1,b2,?_,?_,?_⟩
  · intro he
    have e : j1=j2 := congrArg Fin.val he
    have h := h1 0
    have h' := h2 0
    rw [e] at h
    omega
  · intro v
    refine ⟨h1 v,?_⟩
    change P.y (j1+3*v)%3=1
    rw [hP]
    have h:=h1 v
    omega
  · intro v
    refine ⟨h2 v,?_⟩
    change P.y (j2+3*v)%3=2
    rw [hP]
    have h:=h2 v
    omega

#print axioms original_live_seed
end CollatzConjecture.WeightedCentreOriginalLiveSeedNow
