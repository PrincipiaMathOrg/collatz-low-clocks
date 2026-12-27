import Collatz.Community.Ledger.TriplingFullHorizonResidual

namespace CollatzConjecture.SparseFortyFourAncestor.Certificate

private def step (n : Nat) := if n % 2 = 0 then n / 2 else (3*n+1)/2

private def walk : Nat → Nat → Nat
  | 0,n => n
  | k+1,n => walk k (step n)

private def gain (a : Nat) := if a % 2 = 0 then 1 else 3

private def affineRun : Nat → Nat → Nat → Option (Nat × Nat)
  | 0,a,s => some (a,s)
  | k+1,a,s =>
    if s%2 = 0 then affineRun k (step a) (gain a * (s/2)) else none

private theorem affineStep (a b t : Nat) : step (a+(2*b)*t)=step a+(gain a*b)*t := by
  rw [Nat.mul_assoc, Nat.mul_assoc]
  unfold step gain
  have eq : (a+2*(b*t))%2 = a%2 := by omega
  rw [eq]
  split <;> omega

private theorem replay (k a s f g : Nat) (ok : affineRun k a s = some (f,g)) (t : Nat) :
    walk k (a+s*t)=f+g*t := by
  induction k generalizing a s with
  | zero =>
    change some (a,s) = some (f,g) at ok
    cases ok
    rfl
  | succ k ih =>
    simp only [affineRun] at ok
    split at ok
    next even =>
      have eq : s=2*(s/2) := by omega
      calc walk (k+1) (a+s*t) = walk k (step (a+(2*(s/2))*t)) := by
             change walk k (step (a+s*t)) = _
             exact congrArg (fun n => walk k (step (a+n*t))) eq
           _ = walk k (step a + (gain a*(s/2))*t) := congrArg (walk k) (affineStep a (s/2) t)
           _ = f+g*t := ih _ _ ok
    next bad => contradiction

private def buyer (t : Nat) := 115624464209572666618 + 194522647344910860816*t
private def donor (t : Nat) := 501927058079743 + 844424930131968*t

private theorem upper (t : Nat) : 0 < donor t ∧ 196609*donor t < buyer t ∧
    walk 44 (donor t) = 9*buyer t-1 := by
  have eq := replay 44 501927058079743 844424930131968
    1040620177886153999561 1750703826104197747344 (by decide) t
  unfold donor buyer
  exact ⟨by omega,by omega,by omega⟩

end CollatzConjecture.SparseFortyFourAncestor.Certificate


namespace CollatzConjecture.SparseFortyFourAncestor
open Function

private theorem testAt {b r w k i : ℕ} (address : 10+144*r=b)
    (wp : 0 < w) (paid : 196609*w ≤ b) (reach : shortcutStep^[k] w=9*b-1)
    (kw : k ≤ b.log2+1) (ki : i ≤ b.log2+1)
    (ip : 0 < shortcutStep^[i] b) (ipaid : 196609*shortcutStep^[i] b ≤ b) :
    ¬TriplingFullHorizonResidual.Residual4 b := by
  have f : ResistantTwoBlockNative.forwardCheck b b = true :=
    (ResistantTwoBlockNative.forwardCheck_true b b).mpr ⟨i,ki,ip,ipaid⟩
  have a : TriplingShortAncestorResidual.shortAncestor b (9*b-1) = true :=
    (TriplingShortAncestorResidual.shortAncestor_iff b (9*b-1)).mpr ⟨w,k,wp,paid,kw,reach⟩
  have p : TriplingShortAncestorResidual.extended r = true := by
    delta TriplingShortAncestorResidual.extended
    simp only [address,f,a,Bool.and_self,Bool.or_true]
  have yes : TriplingFullHorizonResidual.test4 r = true := by
    delta TriplingFullHorizonResidual.test4
    delta TriplingSymmetricResidual.test
    simp only [p,Bool.true_or]
  have ix : b/144 = r := by omega
  intro no
  change TriplingFullHorizonResidual.test4 (b/144) = false at no
  rw [ix,yes] at no
  exact Bool.noConfusion no



def buyer (t : ℕ) := 115624464209572666618 + 194522647344910860816*t
def donor (t : ℕ) := 501927058079743 + 844424930131968*t

private theorem clocks (k n : ℕ) : Certificate.walk k n = shortcutStep^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change Certificate.walk k (Certificate.step n) = _
    rw [ih,Function.iterate_succ_apply]
    have h : Certificate.step n = shortcutStep n := by
      delta Certificate.step shortcutStep
      simp only [Nat.even_iff]
    rw [h]

theorem upper (t : ℕ) : 0 < donor t ∧ 196609*donor t < buyer t ∧
    shortcutStep^[44] (donor t) = 9*buyer t-1 := by
  obtain ⟨pos,cost,hit⟩ := Certificate.upper t
  exact ⟨pos,cost,(clocks 44 (donor t)).symm.trans hit⟩

private theorem clock44 (t : ℕ) : 44 ≤ (buyer t).log2+1 := by
  have pos : 0 < buyer t := by unfold buyer; omega
  have big : 17592186044416 ≤ buyer t := by unfold buyer; omega
  have hb : 2^44 ≤ buyer t := big
  have bound := (Nat.le_log2 (by omega : buyer t ≠ 0)).mpr hb
  omega

theorem ancestor (t : ℕ) :
    TriplingShortAncestorResidual.shortAncestor (buyer t) (9*buyer t-1) = true := by
  obtain ⟨pos,cost,hit⟩ := upper t
  exact (TriplingShortAncestorResidual.shortAncestor_iff _ _).mpr
    ⟨donor t,44,pos,Nat.le_of_lt cost,clock44 t,hit⟩

theorem outside (t i : ℕ) (clock : i ≤ (buyer t).log2+1)
    (positive : 0 < shortcutStep^[i] (buyer t))
    (price : 196609*shortcutStep^[i] (buyer t) ≤ buyer t) :
    ¬ TriplingFullHorizonResidual.Residual4 (buyer t) := by
  have address : 10+144*(buyer t/144) = buyer t := by unfold buyer; omega
  obtain ⟨p,c,h⟩ := upper t
  exact testAt address p (Nat.le_of_lt c) h (clock44 t) clock positive price

#print axioms upper
#print axioms ancestor
#print axioms outside
end CollatzConjecture.SparseFortyFourAncestor
