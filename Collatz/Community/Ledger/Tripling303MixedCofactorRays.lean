import Collatz.Community.Ledger.Tripling303AllHeightPurchase

namespace CollatzConjecture.Tripling303MixedCofactorRays

private theorem two_equations (A D N M b e : ℕ) (ap : 0 < A) (dp : 0 < D)
    (np : 0 < N) (mp : 0 < M) (ad : A.Coprime D) (cop : (A*N).Coprime (D*M)) :
    ∃ t p j : ℕ, A*t = b+M*p ∧ D*t = e+N*j := by
  let r := Nat.chineseRemainder cop (A*e) (D*b)
  let X := (A*N*(D*M))*(A*e+D*b+1)+r.val
  have large : A*e+D*b+1 ≤ X := by
    have p : 0 < A*N*(D*M) := by positivity
    exact (Nat.le_mul_of_pos_left _ p).trans (Nat.le_add_right _ _)
  have lift : Nat.ModEq (A*N*(D*M)) X r.val := Nat.ModEq.modulus_mul_add
  have binary := (lift.of_dvd (dvd_mul_right (A*N) (D*M))).trans r.property.1
  have ternary := (lift.of_dvd (dvd_mul_left (D*M) (A*N))).trans r.property.2
  obtain ⟨j,jh⟩ := (Nat.modEq_iff_dvd' (by omega : A*e ≤ X)).mp binary.symm
  obtain ⟨p,ph⟩ := (Nat.modEq_iff_dvd' (by omega : D*b ≤ X)).mp ternary.symm
  have xA : X = A*(e+N*j) := by rw [Nat.mul_add, ←Nat.mul_assoc]; omega
  have xD : X = D*(b+M*p) := by rw [Nat.mul_add, ←Nat.mul_assoc]; omega
  obtain ⟨t,xt⟩ := ad.mul_dvd_of_dvd_of_dvd (show A ∣ X from ⟨_, xA⟩) (show D ∣ X from ⟨_, xD⟩)
  refine ⟨t,p,j, Nat.eq_of_mul_eq_mul_left dp ?_, Nat.eq_of_mul_eq_mul_left ap ?_⟩
  · calc D*(A*t) = (A*D)*t := by ring
         _ = X := xt.symm
         _ = _ := xD
  · calc A*(D*t) = (A*D)*t := by ring
         _ = X := xt.symm
         _ = _ := xA

private theorem odd_two (i : ℕ) : ∃ z : ℕ, 2^(1+2*i) = 2+3*z := by
  induction i with
  | zero => exact ⟨0,rfl⟩
  | succ i ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨2+4*z, ?_⟩
    rw [show 1+2*(i+1)=(1+2*i)+2 by omega, pow_add, hz]
    ring

/-- Coordinates include the ternary precision of the landed mixed row and
the exact odd cofactor at the prescribed binary height. -/
def OnRay (h m k : ℕ) : Prop := ∃ s t j : ℕ,
    3^m ∣ k ∧ t%2 = 1 ∧ 64 ≤ (2:ℕ)^s ∧ 16*3^h ≤ 2^(h+s) ∧ 2^(h+s) < 64*3^h ∧
    2^h*t = 308+486*k ∧ 3^h*t = 1+2^s*(8377+12288*j)

/-- For EVERY exact binary height h≥31 and EVERY ternary precision m, a
whole nonempty arithmetic progression of physical indices satisfies the
all-height purchase theorem. -/
theorem cofinal_rays (h m : ℕ) (height : 31 ≤ h) :
    ∃ base stride : ℕ, 0 < stride ∧ ∀ z : ℕ, OnRay h m (base+stride*z) := by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  obtain ⟨i,long,lo,hi⟩ := Tripling303AllHeightPurchase.window (g+1) height
  let s := 1+2*i
  let A : ℕ := 2^g
  let D : ℕ := 3^g
  let M : ℕ := 3^(5+m)
  let N : ℕ := 2^(s+12)
  obtain ⟨v,hv⟩ := odd_two i
  let e := 5585+8377*v
  have target : 3*e = 1+2^s*8377 := by dsimp [e,s]; rw [hv]; omega
  have ad : A.Coprime D := ((by decide : Nat.Coprime 2 3).pow_left g).pow_right g
  have cop : (A*N).Coprime (D*M) := by
    dsimp only [A,N,D,M]
    rw [←pow_add, ←pow_add]
    exact ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨seed,p,j,at0,dt0⟩ := two_equations A D N M 154 e
    (by dsimp [A]; positivity) (by dsimp [D]; positivity)
    (by dsimp [N]; positivity) (by dsimp [M]; positivity) ad cop
  have ms : M = 243*3^m := by dsimp [M]; rw [pow_add]; rfl
  have ns : N = 2^s*4096 := by dsimp [N]; rw [pow_add]; rfl
  refine ⟨3^m*p, 3^m*A*N, by dsimp [A,N]; positivity, ?_⟩
  intro z
  let t := seed+N*M*z
  let j' := j+D*M*z
  have at' : A*t = 154+M*(p+A*N*z) := by dsimp only [t]; rw [Nat.mul_add,at0]; ring
  have dt' : D*t = e+N*j' := by dsimp only [t,j']; rw [Nat.mul_add,dt0]; ring
  have physical : 2^(g+1)*t = 308+486*(3^m*p+3^m*A*N*z) := by
    rw [show (2:ℕ)^(g+1)*t = 2*(A*t) by dsimp [A]; ring, at', ms]
    ring
  have cut : 3^(g+1)*t = 1+2^s*(8377+12288*j') := by
    rw [show (3:ℕ)^(g+1)*t = 3*(D*t) by dsimp [D]; ring, dt', Nat.mul_add, target, ns]
    ring
  have eb : (2:ℕ)^s%2 = 0 := by dsimp [s]; rw [pow_add]; simp
  have odd : t%2 = 1 := by
    by_contra bad
    have zero : t%2=0 := by omega
    have lt0 : (3^(g+1)*t)%2=0 := by rw [Nat.mul_mod,zero]; simp
    have rt1 : (1+2^s*(8377+12288*j'))%2=1 := by
      rw [Nat.add_mod, Nat.mul_mod (2^s) _ 2, eb]; simp
    rw [cut,rt1] at lt0
    contradiction
  exact ⟨s,t,j',⟨p+A*N*z,by ring⟩,odd,long,lo,hi,physical,cut⟩

#print axioms cofinal_rays
end CollatzConjecture.Tripling303MixedCofactorRays
