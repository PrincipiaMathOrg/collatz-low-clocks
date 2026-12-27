import Collatz.Community.Ledger.WeightedCentreGradeDigitLiftNow

namespace CollatzConjecture.WeightedCentreLookaheadPermutationNow
open WeightedCentreGradeDigitLiftNow
set_option maxHeartbeats 5000000

/-- The cleared grade function induces an actual permutation
of every finite ternary digit grid, by exact weighted lifting. -/
def digitMap (H : ℕ) (x : ℕ→ℕ) (r : Fin (3^H)) : Fin (3^H) :=
  ⟨x r.val%3^H,Nat.mod_lt _ (by positivity)⟩

theorem quotient_bijective (q H w c : ℕ) (x : ℕ→ℕ)
    (hu : w%3≠0) (hx : ∀ v, 3^(q+2)*x v+c=w*(2:ℕ)^(66*3^q*v)) :
    Function.Bijective (digitMap H x) := by
  have hs : Function.Surjective (digitMap H x) := by
    intro r
    obtain ⟨j,hj,hph⟩ := quotient_lift q H w c x hu hx r.val
    refine ⟨⟨j,hj⟩,?_⟩
    apply Fin.ext
    change x j%3^H=r.val
    have h := hph 0
    change x (j+3^H*0)%3^H=r.val%3^H at h
    simpa only [mul_zero,add_zero,Nat.mod_eq_of_lt r.isLt] using h
  exact ⟨Finite.injective_iff_surjective.mpr hs,hs⟩

/-- On a fixed grade child, the next grade digit permutes all
three mod-nine residues with the fixed low digit. This is the
actual counting bridge used for physical unit clock profiles. -/
def lookDigit (x : ℕ→ℕ) (r t : Fin 3) : Fin 3 :=
  ⟨(x (r.val+3*t.val)/3)%3,Nat.mod_lt _ (by decide)⟩

theorem lookahead_bijective (q w c : ℕ) (x : ℕ→ℕ)
    (hu : w%3≠0) (hx : ∀ v, 3^(q+2)*x v+c=w*(2:ℕ)^(66*3^q*v))
    (r : Fin 3) :
    Function.Bijective (lookDigit x r) := by
  have hj1 := (quotient_bijective q 1 w c x hu hx).1
  have hs : Function.Surjective (lookDigit x r) := by
    intro t
    let R : ℕ := x r.val%3+3*t.val
    have hR : R<9 := by dsimp [R];have := t.isLt;omega
    obtain ⟨j,hj,hph⟩ := quotient_lift q 2 w c x hu hx R
    have hj9 : j<9 := by simpa using hj
    have hmod : x j%9=R := by
      have h:=hph 0
      change x (j+3^2*0)%3^2=R%3^2 at h
      norm_num at h
      simpa only [Nat.mod_eq_of_lt hR] using h
    have hde : j=j%3+3*(j/3) := by omega
    have hlow : x j%3=x (j%3)%3 := by
      have h:=quotient_period q 1 w c x hx (j%3) (j/3)
      change x (j%3+3^1*(j/3))%3^1=x (j%3)%3^1 at h
      simpa only [pow_one,←hde] using h
    have hlow' : x (j%3)%3=x r.val%3 := by
      dsimp [R] at hmod
      omega
    let J : Fin (3^1) := ⟨j%3,by simpa only [pow_one] using Nat.mod_lt j (by decide : 0<3)⟩
    let r' : Fin (3^1) := ⟨r.val,by simpa only [pow_one] using r.isLt⟩
    have hd : digitMap 1 x J=digitMap 1 x r' := by
      apply Fin.ext
      simpa only [digitMap,J,r',pow_one] using hlow'
    have hjr : j%3=r.val := congrArg Fin.val (hj1 hd)
    have hj3 : j/3<3 := by omega
    refine ⟨⟨j/3,hj3⟩,?_⟩
    apply Fin.ext
    change (x (r.val+3*(j/3))/3)%3=t.val
    rw [←hjr,←hde]
    dsimp [R] at hmod
    have := t.isLt
    omega
  exact ⟨Finite.injective_iff_surjective.mpr hs,hs⟩

theorem lookahead_exact (q w c : ℕ) (x : ℕ→ℕ)
    (hx : ∀ v, 3^(q+2)*x v+c=w*(2:ℕ)^(66*3^q*v))
    (r t : Fin 3) :
    x (r.val+3*t.val)%9=x r.val%3+3*(lookDigit x r t).val := by
  have h := quotient_period q 1 w c x hx r.val t.val
  change x (r.val+3^1*t.val)%3^1=x r.val%3^1 at h
  rw [pow_one] at h
  change x (r.val+3*t.val)%9=x r.val%3+3*((x (r.val+3*t.val)/3)%3)
  omega

#print axioms quotient_bijective
#print axioms lookahead_bijective
#print axioms lookahead_exact
end CollatzConjecture.WeightedCentreLookaheadPermutationNow
