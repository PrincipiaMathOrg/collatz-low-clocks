import Collatz.Community.Ledger.SignedPairSeparation
import Collatz.Community.Ledger.ReverseTypedFrontier
namespace CollatzConjecture.HeightTwoLargeWall
open Function
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000
def exponent (t : ℕ) := 790+54*t
def source (t : ℕ) := 2^(exponent t)-78
def witness (t : ℕ) := AllDyadicPhysicalGates.gate (exponent t-10)
private def book : List (ℕ×ℕ) := [(78,703),(39,1054),(58,527),(29,790),(43,395),(64,592),(32,296),(16,148),(8,74),(4,37),(2,55),(1,82),(1,41),(1,61),(1,91),(1,136),(1,68),(1,34),(1,17),(1,25),(1,37),(1,55)]

theorem shape (t : ℕ) : source t+78=2^(exponent t) := by
  have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 32≤exponent t by unfold exponent;omega)
  unfold source;omega

theorem residues (t : ℕ) : source t%10368=10162 ∧ source t%147456=65458 ∧
    source t%589824≠128971 ∧ ¬3^171 ∣ 32*source t-5 := by
  have mod : (2:ℕ)^(exponent t) ≡ 2^790 [MOD 81] := by
    unfold exponent;rw [pow_add,pow_mul]
    have per : (2:ℕ)^54 ≡ 1 [MOD 81] := by decide +kernel
    simpa only [one_pow,Nat.mul_one] using (per.pow t).mul_left (2^790)
  have m : (2:ℕ)^(exponent t)%81=2^790%81 := mod
  have dv : 16384∣(2:ℕ)^(exponent t) := pow_dvd_pow 2 (show 14≤exponent t by unfold exponent;omega)
  have e:=shape t
  refine ⟨by omega,by omega,by omega,?_⟩
  intro big
  obtain ⟨u,f⟩:=(by decide +kernel : (81:ℕ)∣3^171).trans big
  omega

theorem not_mixed (t e : ℕ) : source t+12≠2^e := by
  have cap:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 30≤exponent t-1 by unfold exponent;omega)
  have half : (2:ℕ)^(exponent t)=2*2^(exponent t-1) := by
    calc (2:ℕ)^(exponent t)=2^(1+(exponent t-1)) := congrArg (fun z : ℕ => (2:ℕ)^z) (by unfold exponent;omega)
         _ = _ := by rw [pow_add];rfl
  intro same
  have s:=shape t
  have upper : (2:ℕ)^e<2^(exponent t) := by omega
  have le:=(Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp upper
  have low:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show e≤exponent t-1 by omega)
  omega

theorem horizon (t : ℕ) : IndependentParentEndpoints.horizon (source t)<exponent t := by
  have eq:=shape t
  have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 32≤exponent t by unfold exponent;omega)
  have log : (source t).log2<exponent t := (Nat.log2_lt (by omega)).mpr (by omega)
  unfold IndependentParentEndpoints.horizon exponent at *;omega

theorem bound (t j : ℕ) (lim : j≤exponent t) : source t≤78*shortcutStep^[j] (source t) := by
  apply ExactGateReflection.bound (d:=78) (by decide)
  rw [shape];exact pow_dvd_pow 2 lim

theorem apart (t j : ℕ) (lim : j≤exponent t) :
    shortcutStep^[j] (source t)≠shortcutStep^[j] (9*source t-1) := by
  obtain ⟨lo,hi,ne⟩:=SignedPairSeparation.orbit (book:=book) (M:=1054)
    (s:=78) (z:=703) (by decide +kernel) (by decide +kernel) (exponent t)
  have eq:=shape t
  have pp:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 32≤exponent t by unfold exponent;omega)
  exact SignedPairSeparation.apart (by decide : 0<78) eq (by omega) lo hi ne lim

theorem geometry (t : ℕ) : source t≤8*witness t ∧ witness t<196609*ReverseTypedFrontier.size (source t) := by
  let b:=source t
  let h:=IndependentParentEndpoints.horizon b
  let z:=(2:ℕ)^(exponent t-10)
  have pp:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 32≤exponent t-10 by unfold exponent;omega)
  have split : (2:ℕ)^(exponent t)=1024*z := by
    dsimp [z];rw [show (1024:ℕ)=2^10 by decide,←pow_add];congr 1;unfold exponent;omega
  have eq:=shape t
  have w : witness t=243*z-1430 := rfl
  obtain ⟨j,lim,small⟩:=IndependentParentEndpoints.attains b h
  have upto : h<exponent t := horizon t
  have floor:=bound t j (lim.trans upto.le)
  change b≤78*shortcutStep^[j] b at floor
  rw [small] at floor
  have past : IndependentParentEndpoints.least b h≤ReverseTypedFrontier.size b := le_max_left ..
  change b+78=2^(exponent t) at eq
  change b≤8*witness t ∧ witness t<196609*ReverseTypedFrontier.size b
  omega

#print axioms residues
#print axioms apart
#print axioms geometry
end CollatzConjecture.HeightTwoLargeWall
