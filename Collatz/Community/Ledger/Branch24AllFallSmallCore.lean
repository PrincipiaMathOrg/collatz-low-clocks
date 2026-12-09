import Collatz.Community.Ledger.Branch24AtlasCertificate
import Collatz.Community.Ledger.RapidRiseOrderCertificate


/-!
All-fall boundary certificates for bounded initial odd cofactors. These
reuse the exact shared-cofactor Run equations and source-budget argument
from C4's CofactorRiseSoundness. The signed-log atlas shares the existing
modular exclusions; no analytic estimate or complete unrestricted row is
assumed. Original C4/Run/Mathlib/order/certificate authors retain credit.
-/
namespace CollatzConjecture.Branch24BoundaryTheory
open ThreeRiseArithmetic Branch24SignedLogTheory Branch24LogAtlas
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def target (k e : ℕ) : ℕ := (1+2^k-(2^e%2^k))%2^k

theorem mod_of_sum (M A V z : ℕ) (hm : 0<M)
    (h : A+V=M*z+1) : A%M=(1+M-(V%M))%M := by
  have hle : V%M≤1+M := by have:=Nat.mod_lt V hm;omega
  have hc := congrArg (fun n : ℕ=>(n:ZMod M)) h
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,Nat.cast_one] at hc
  have hr : ((1+M-(V%M):ℕ):ZMod M)=1-(V:ZMod M) := by
    rw [Nat.cast_sub hle,Nat.cast_add,Nat.cast_one,ZMod.natCast_self,add_zero,ZMod.natCast_mod]
  apply (ZMod.natCast_eq_natCast_iff' A (1+M-(V%M)) M).mp
  rw [hr]
  exact eq_sub_of_add_eq hc

theorem source_budget {a N C t : ℕ} (ht : 0<t)
    (hs : 2^a*t≤2^N) (hC : C=0 ∨ 2^(C-1)<t) : a+C≤N := by
  by_cases hz : C=0
  · subst C
    have hpow : (2:ℕ)^a≤2^N := by nlinarith [show 0<(2:ℕ)^a by positivity]
    by_contra! hn
    have hlt : (2:ℕ)^N<2^a := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  · have hlower := hC.resolve_left hz
    by_contra! hn
    have hle : N≤a+(C-1) := by omega
    have hpow : (2:ℕ)^N≤2^(a+(C-1)) := by gcongr
    rw [pow_add] at hpow
    have hstrict := Nat.mul_lt_mul_of_pos_left hlower (show 0<(2:ℕ)^a by positivity)
    omega

theorem run_bounds (d : Cofactor) (hd : d∈cofactors)
    {N a e b f x y z : ℕ} (r₁ : Run a e x y) (r₂ : Run b f y z)
    (hx : x+1=2^a*d.t) (hs : x+1≤2^N) (hN : N≤exponentCeiling) :
    e<49 ∧ e+b<49 ∧ a+d.h≤N := by
  obtain ⟨t,ht,_,hxt,hyt⟩ := run_quotient r₁
  have heqt : t=d.t := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a)
    exact hxt.symm.trans hx
  subst t
  have ha : 0<a := by have:=r₁.apos;omega
  have haU : a≤exponentCeiling := (run_source_bound r₁ hs).trans hN
  have he : e<49 := by
    by_contra! hn
    have hdv : modulus ∣ 2^e := by rw [modulus_eq];exact pow_dvd_pow 2 hn
    have hm : 1 < modulus := by decide
    apply no_root d hd 0 (by decide) a ha haU
    rw [hyt,Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd hdv]
    simp only [zero_mul,Nat.zero_mod,zero_add,Nat.mod_eq_of_lt hm,targetValue,ite_true]
  obtain ⟨v,hyv,_⟩ := r₂.quotient
  have hjoin : 3^a*d.t+2^e=2^(e+b)*v+1 := by
    calc
      _=2^e*(y+1)+1 := by nlinarith [hyt]
      _=2^e*(2^b*v)+1 := by rw [hyv]
      _=2^(e+b)*v+1 := by rw [pow_add];ring
  have heb : e+b<49 := by
    by_contra! hn
    obtain ⟨w,hw⟩ : modulus ∣ 2^(e+b) := by rw [modulus_eq];exact pow_dvd_pow 2 hn
    have hm : 3^a*d.t+2^e=modulus*(w*v)+1 := by rw [hjoin,hw];ring
    have hmod := mod_of_sum modulus (3^a*d.t) (2^e) (w*v) (by decide) hm
    apply no_root d hd e he a ha haU
    have he0 : e≠0 := by have:=r₁.epos;omega
    simpa only [targetValue,ite_eq_right he0] using hmod
  refine ⟨he,heb,?_⟩
  apply source_budget ht
  · simpa only [←hx] using hs
  · exact (cofactor_sound d hd).2.2.1

def residue (a t : ℕ) : ℕ := (fastPow 3 a modulus*t)%modulus

theorem residue_mod (a t k : ℕ) (hk : k≤49) :
    residue a t%2^k=(3^a*t)%2^k := by
  have hd : (2:ℕ)^k ∣ modulus := by rw [modulus_eq];exact pow_dvd_pow 2 hk
  calc
    _=((3^a*t)%modulus)%2^k := by simp only [residue,fastPow_def,Nat.mul_mod,Nat.mod_mod]
    _=(3^a*t)%2^k := Nat.mod_mod_of_dvd _ hd

def forceNat (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with | 0=>f 0 | k+1=>f (k+1)

theorem forceNat_eq (n : ℕ) (f : ℕ → Bool) : forceNat n f=f n := by
  cases n <;> rfl

def boundaryCheck (N K : ℕ) (d : Cofactor) : Bool :=
  (List.range (47-K-d.h)).all fun delta=>
    if d.h+delta<N then
      forceNat (residue (N-d.h-delta) d.t) fun R=>
        (List.range' 1 48).all fun e=>
          let j := d.h+K+1+delta
          if e+j<49 then decide (R%2^(e+j)≠target (e+j) e) else true
    else true

/-- Only the short boundary interval can violate a requested score. The
global signed-log proof handles every other first exponent and fall. -/
theorem checked_bound (d : Cofactor) (hd : d∈cofactors)
    {N K a e b f x y z : ℕ} (r₁ : Run a e x y) (r₂ : Run b f y z)
    (hx : x+1=2^a*d.t) (hs : x+1≤2^N) (hN : N≤exponentCeiling)
    (hc : boundaryCheck N K d=true) : a+b≤N+K := by
  obtain ⟨he,heb,hab⟩ := run_bounds d hd r₁ r₂ hx hs hN
  by_contra! hbad
  let delta := N-(a+d.h)
  have heq : a+d.h+delta=N := by dsimp [delta];omega
  have hdlt : delta<47-K-d.h := by have:=r₁.epos;omega
  have hdpos : d.h+delta<N := by have:=r₁.apos;omega
  have hacalc : N-d.h-delta=a := by omega
  have hn := (List.all_eq_true.mp hc) delta (List.mem_range.mpr hdlt)
  have hrange : (List.range' 1 48).all (fun e=>
      if e+(d.h+K+1+delta)<49 then
        decide (residue a d.t%2^(e+(d.h+K+1+delta))≠
          target (e+(d.h+K+1+delta)) e) else true)=true := by
    simpa only [boundaryCheck,ite_eq_left hdpos,forceNat_eq,hacalc] using hn
  have hej : e+(d.h+K+1+delta)<49 := by omega
  have hne := (List.all_eq_true.mp hrange) e
    (by simp only [List.mem_range'_1];have:=r₁.epos;omega)
  have hneq : residue a d.t%2^(e+(d.h+K+1+delta))≠
      target (e+(d.h+K+1+delta)) e := by
    simpa only [ite_eq_left hej,decide_eq_true_eq] using hne
  let k := e+(d.h+K+1+delta)
  have hkb : k≤e+b := by dsimp [k];omega
  have hk49 : k≤49 := by dsimp [k];omega
  obtain ⟨t,_,_,hxt,hyt⟩ := run_quotient r₁
  have ht : t=d.t := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a)
    exact hxt.symm.trans hx
  subst t
  obtain ⟨v,hyv,_⟩ := r₂.quotient
  have hjoin : 3^a*d.t+2^e=2^(e+b)*v+1 := by
    calc
      _=2^e*(y+1)+1 := by nlinarith [hyt]
      _=2^e*(2^b*v)+1 := by rw [hyv]
      _=2^(e+b)*v+1 := by rw [pow_add];ring
  obtain ⟨w,hw⟩ : (2:ℕ)^k ∣ 2^(e+b) := pow_dvd_pow 2 hkb
  have hm : 3^a*d.t+2^e=2^k*(w*v)+1 := by rw [hjoin,hw];ring
  apply hneq
  rw [residue_mod _ _ _ hk49]
  exact mod_of_sum (2^k) (3^a*d.t) (2^e) (w*v) (Nat.two_pow_pos k) hm

#print axioms run_bounds
#print axioms residue_mod
#print axioms checked_bound
end CollatzConjecture.Branch24BoundaryTheory


namespace CollatzConjecture.Branch24BoundaryChunks
open Branch24LogAtlas Branch24BoundaryTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

def slice (i : ℕ) : List Cofactor := (cofactors.drop (32*i)).take 32

theorem slices_cover : (List.range 16).flatMap slice=cofactors := by decide +kernel

theorem all_of_slices (N K : ℕ)
    (h : ∀ i∈List.range 16,(slice i).all (boundaryCheck N K)=true) :
    cofactors.all (boundaryCheck N K)=true := by
  apply List.all_eq_true.mpr
  intro d hd
  have hd' : d∈(List.range 16).flatMap slice := by rw [slices_cover];exact hd
  obtain ⟨i,hi,hd''⟩ := List.mem_flatMap.mp hd'
  exact (List.all_eq_true.mp (h i hi)) d hd''

theorem large_slack (N K : ℕ) (hK : 47≤K) (d : Cofactor) :
    boundaryCheck N K d=true := by
  have hzero : 47-K-d.h=0 := by omega
  simp only [boundaryCheck,hzero,List.range_zero,List.all_nil]

#print axioms slices_cover
#print axioms all_of_slices
end CollatzConjecture.Branch24BoundaryChunks

namespace CollatzConjecture.Branch24Boundary224519Part0
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c0 : (slice 0).all (boundaryCheck 224519 17)=true := by decide +kernel
#print axioms c0
theorem c1 : (slice 1).all (boundaryCheck 224519 17)=true := by decide +kernel
#print axioms c1
theorem c2 : (slice 2).all (boundaryCheck 224519 17)=true := by decide +kernel
#print axioms c2
theorem c3 : (slice 3).all (boundaryCheck 224519 17)=true := by decide +kernel
#print axioms c3
end CollatzConjecture.Branch24Boundary224519Part0

namespace CollatzConjecture.Branch24Boundary224519Part1
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c4 : (slice 4).all (boundaryCheck 224519 17)=true := by decide +kernel
#print axioms c4
theorem c5 : (slice 5).all (boundaryCheck 224519 17)=true := by decide +kernel
#print axioms c5
theorem c6 : (slice 6).all (boundaryCheck 224519 17)=true := by decide +kernel
#print axioms c6
theorem c7 : (slice 7).all (boundaryCheck 224519 17)=true := by decide +kernel
#print axioms c7
end CollatzConjecture.Branch24Boundary224519Part1

namespace CollatzConjecture.Branch24Boundary224519Part2
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c8 : (slice 8).all (boundaryCheck 224519 17)=true := by decide +kernel
#print axioms c8
theorem c9 : (slice 9).all (boundaryCheck 224519 17)=true := by decide +kernel
#print axioms c9
theorem c10 : (slice 10).all (boundaryCheck 224519 17)=true := by decide +kernel
#print axioms c10
theorem c11 : (slice 11).all (boundaryCheck 224519 17)=true := by decide +kernel
#print axioms c11
end CollatzConjecture.Branch24Boundary224519Part2

namespace CollatzConjecture.Branch24Boundary224519Part3
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c12 : (slice 12).all (boundaryCheck 224519 17)=true := by decide +kernel
#print axioms c12
theorem c13 : (slice 13).all (boundaryCheck 224519 17)=true := by decide +kernel
#print axioms c13
theorem c14 : (slice 14).all (boundaryCheck 224519 17)=true := by decide +kernel
#print axioms c14
theorem c15 : (slice 15).all (boundaryCheck 224519 17)=true := by decide +kernel
#print axioms c15
end CollatzConjecture.Branch24Boundary224519Part3

namespace CollatzConjecture.Branch24Boundary235745Part0
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c0 : (slice 0).all (boundaryCheck 235745 16)=true := by decide +kernel
#print axioms c0
theorem c1 : (slice 1).all (boundaryCheck 235745 16)=true := by decide +kernel
#print axioms c1
theorem c2 : (slice 2).all (boundaryCheck 235745 16)=true := by decide +kernel
#print axioms c2
theorem c3 : (slice 3).all (boundaryCheck 235745 16)=true := by decide +kernel
#print axioms c3
end CollatzConjecture.Branch24Boundary235745Part0

namespace CollatzConjecture.Branch24Boundary235745Part1
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c4 : (slice 4).all (boundaryCheck 235745 16)=true := by decide +kernel
#print axioms c4
theorem c5 : (slice 5).all (boundaryCheck 235745 16)=true := by decide +kernel
#print axioms c5
theorem c6 : (slice 6).all (boundaryCheck 235745 16)=true := by decide +kernel
#print axioms c6
theorem c7 : (slice 7).all (boundaryCheck 235745 16)=true := by decide +kernel
#print axioms c7
end CollatzConjecture.Branch24Boundary235745Part1

namespace CollatzConjecture.Branch24Boundary235745Part2
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c8 : (slice 8).all (boundaryCheck 235745 16)=true := by decide +kernel
#print axioms c8
theorem c9 : (slice 9).all (boundaryCheck 235745 16)=true := by decide +kernel
#print axioms c9
theorem c10 : (slice 10).all (boundaryCheck 235745 16)=true := by decide +kernel
#print axioms c10
theorem c11 : (slice 11).all (boundaryCheck 235745 16)=true := by decide +kernel
#print axioms c11
end CollatzConjecture.Branch24Boundary235745Part2

namespace CollatzConjecture.Branch24Boundary235745Part3
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c12 : (slice 12).all (boundaryCheck 235745 16)=true := by decide +kernel
#print axioms c12
theorem c13 : (slice 13).all (boundaryCheck 235745 16)=true := by decide +kernel
#print axioms c13
theorem c14 : (slice 14).all (boundaryCheck 235745 16)=true := by decide +kernel
#print axioms c14
theorem c15 : (slice 15).all (boundaryCheck 235745 16)=true := by decide +kernel
#print axioms c15
end CollatzConjecture.Branch24Boundary235745Part3

namespace CollatzConjecture.Branch24Boundary384012Part0
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c0 : (slice 0).all (boundaryCheck 384012 16)=true := by decide +kernel
#print axioms c0
theorem c1 : (slice 1).all (boundaryCheck 384012 16)=true := by decide +kernel
#print axioms c1
theorem c2 : (slice 2).all (boundaryCheck 384012 16)=true := by decide +kernel
#print axioms c2
theorem c3 : (slice 3).all (boundaryCheck 384012 16)=true := by decide +kernel
#print axioms c3
end CollatzConjecture.Branch24Boundary384012Part0

namespace CollatzConjecture.Branch24Boundary384012Part1
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c4 : (slice 4).all (boundaryCheck 384012 16)=true := by decide +kernel
#print axioms c4
theorem c5 : (slice 5).all (boundaryCheck 384012 16)=true := by decide +kernel
#print axioms c5
theorem c6 : (slice 6).all (boundaryCheck 384012 16)=true := by decide +kernel
#print axioms c6
theorem c7 : (slice 7).all (boundaryCheck 384012 16)=true := by decide +kernel
#print axioms c7
end CollatzConjecture.Branch24Boundary384012Part1

namespace CollatzConjecture.Branch24Boundary384012Part2
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c8 : (slice 8).all (boundaryCheck 384012 16)=true := by decide +kernel
#print axioms c8
theorem c9 : (slice 9).all (boundaryCheck 384012 16)=true := by decide +kernel
#print axioms c9
theorem c10 : (slice 10).all (boundaryCheck 384012 16)=true := by decide +kernel
#print axioms c10
theorem c11 : (slice 11).all (boundaryCheck 384012 16)=true := by decide +kernel
#print axioms c11
end CollatzConjecture.Branch24Boundary384012Part2

namespace CollatzConjecture.Branch24Boundary384012Part3
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c12 : (slice 12).all (boundaryCheck 384012 16)=true := by decide +kernel
#print axioms c12
theorem c13 : (slice 13).all (boundaryCheck 384012 16)=true := by decide +kernel
#print axioms c13
theorem c14 : (slice 14).all (boundaryCheck 384012 16)=true := by decide +kernel
#print axioms c14
theorem c15 : (slice 15).all (boundaryCheck 384012 16)=true := by decide +kernel
#print axioms c15
end CollatzConjecture.Branch24Boundary384012Part3

namespace CollatzConjecture.Branch24Boundary647476Part0
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c0 : (slice 0).all (boundaryCheck 647476 17)=true := by decide +kernel
#print axioms c0
theorem c1 : (slice 1).all (boundaryCheck 647476 17)=true := by decide +kernel
#print axioms c1
theorem c2 : (slice 2).all (boundaryCheck 647476 17)=true := by decide +kernel
#print axioms c2
theorem c3 : (slice 3).all (boundaryCheck 647476 17)=true := by decide +kernel
#print axioms c3
end CollatzConjecture.Branch24Boundary647476Part0

namespace CollatzConjecture.Branch24Boundary647476Part1
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c4 : (slice 4).all (boundaryCheck 647476 17)=true := by decide +kernel
#print axioms c4
theorem c5 : (slice 5).all (boundaryCheck 647476 17)=true := by decide +kernel
#print axioms c5
theorem c6 : (slice 6).all (boundaryCheck 647476 17)=true := by decide +kernel
#print axioms c6
theorem c7 : (slice 7).all (boundaryCheck 647476 17)=true := by decide +kernel
#print axioms c7
end CollatzConjecture.Branch24Boundary647476Part1

namespace CollatzConjecture.Branch24Boundary647476Part2
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c8 : (slice 8).all (boundaryCheck 647476 17)=true := by decide +kernel
#print axioms c8
theorem c9 : (slice 9).all (boundaryCheck 647476 17)=true := by decide +kernel
#print axioms c9
theorem c10 : (slice 10).all (boundaryCheck 647476 17)=true := by decide +kernel
#print axioms c10
theorem c11 : (slice 11).all (boundaryCheck 647476 17)=true := by decide +kernel
#print axioms c11
end CollatzConjecture.Branch24Boundary647476Part2

namespace CollatzConjecture.Branch24Boundary647476Part3
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c12 : (slice 12).all (boundaryCheck 647476 17)=true := by decide +kernel
#print axioms c12
theorem c13 : (slice 13).all (boundaryCheck 647476 17)=true := by decide +kernel
#print axioms c13
theorem c14 : (slice 14).all (boundaryCheck 647476 17)=true := by decide +kernel
#print axioms c14
theorem c15 : (slice 15).all (boundaryCheck 647476 17)=true := by decide +kernel
#print axioms c15
end CollatzConjecture.Branch24Boundary647476Part3

namespace CollatzConjecture.Branch24Boundary1039710Part0
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c0 : (slice 0).all (boundaryCheck 1039710 20)=true := by decide +kernel
#print axioms c0
theorem c1 : (slice 1).all (boundaryCheck 1039710 20)=true := by decide +kernel
#print axioms c1
theorem c2 : (slice 2).all (boundaryCheck 1039710 20)=true := by decide +kernel
#print axioms c2
theorem c3 : (slice 3).all (boundaryCheck 1039710 20)=true := by decide +kernel
#print axioms c3
end CollatzConjecture.Branch24Boundary1039710Part0

namespace CollatzConjecture.Branch24Boundary1039710Part1
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c4 : (slice 4).all (boundaryCheck 1039710 20)=true := by decide +kernel
#print axioms c4
theorem c5 : (slice 5).all (boundaryCheck 1039710 20)=true := by decide +kernel
#print axioms c5
theorem c6 : (slice 6).all (boundaryCheck 1039710 20)=true := by decide +kernel
#print axioms c6
theorem c7 : (slice 7).all (boundaryCheck 1039710 20)=true := by decide +kernel
#print axioms c7
end CollatzConjecture.Branch24Boundary1039710Part1

namespace CollatzConjecture.Branch24Boundary1039710Part2
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c8 : (slice 8).all (boundaryCheck 1039710 20)=true := by decide +kernel
#print axioms c8
theorem c9 : (slice 9).all (boundaryCheck 1039710 20)=true := by decide +kernel
#print axioms c9
theorem c10 : (slice 10).all (boundaryCheck 1039710 20)=true := by decide +kernel
#print axioms c10
theorem c11 : (slice 11).all (boundaryCheck 1039710 20)=true := by decide +kernel
#print axioms c11
end CollatzConjecture.Branch24Boundary1039710Part2

namespace CollatzConjecture.Branch24Boundary1039710Part3
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c12 : (slice 12).all (boundaryCheck 1039710 20)=true := by decide +kernel
#print axioms c12
theorem c13 : (slice 13).all (boundaryCheck 1039710 20)=true := by decide +kernel
#print axioms c13
theorem c14 : (slice 14).all (boundaryCheck 1039710 20)=true := by decide +kernel
#print axioms c14
theorem c15 : (slice 15).all (boundaryCheck 1039710 20)=true := by decide +kernel
#print axioms c15
end CollatzConjecture.Branch24Boundary1039710Part3

namespace CollatzConjecture.Branch24Boundary1787745Part0
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c0 : (slice 0).all (boundaryCheck 1787745 17)=true := by decide +kernel
#print axioms c0
theorem c1 : (slice 1).all (boundaryCheck 1787745 17)=true := by decide +kernel
#print axioms c1
theorem c2 : (slice 2).all (boundaryCheck 1787745 17)=true := by decide +kernel
#print axioms c2
theorem c3 : (slice 3).all (boundaryCheck 1787745 17)=true := by decide +kernel
#print axioms c3
end CollatzConjecture.Branch24Boundary1787745Part0

namespace CollatzConjecture.Branch24Boundary1787745Part1
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c4 : (slice 4).all (boundaryCheck 1787745 17)=true := by decide +kernel
#print axioms c4
theorem c5 : (slice 5).all (boundaryCheck 1787745 17)=true := by decide +kernel
#print axioms c5
theorem c6 : (slice 6).all (boundaryCheck 1787745 17)=true := by decide +kernel
#print axioms c6
theorem c7 : (slice 7).all (boundaryCheck 1787745 17)=true := by decide +kernel
#print axioms c7
end CollatzConjecture.Branch24Boundary1787745Part1

namespace CollatzConjecture.Branch24Boundary1787745Part2
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c8 : (slice 8).all (boundaryCheck 1787745 17)=true := by decide +kernel
#print axioms c8
theorem c9 : (slice 9).all (boundaryCheck 1787745 17)=true := by decide +kernel
#print axioms c9
theorem c10 : (slice 10).all (boundaryCheck 1787745 17)=true := by decide +kernel
#print axioms c10
theorem c11 : (slice 11).all (boundaryCheck 1787745 17)=true := by decide +kernel
#print axioms c11
end CollatzConjecture.Branch24Boundary1787745Part2

namespace CollatzConjecture.Branch24Boundary1787745Part3
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
attribute [local irreducible] boundaryCheck slice
theorem c12 : (slice 12).all (boundaryCheck 1787745 17)=true := by decide +kernel
#print axioms c12
theorem c13 : (slice 13).all (boundaryCheck 1787745 17)=true := by decide +kernel
#print axioms c13
theorem c14 : (slice 14).all (boundaryCheck 1787745 17)=true := by decide +kernel
#print axioms c14
theorem c15 : (slice 15).all (boundaryCheck 1787745 17)=true := by decide +kernel
#print axioms c15
end CollatzConjecture.Branch24Boundary1787745Part3

namespace CollatzConjecture.Branch24BoundariesComplete
open Branch24LogAtlas Branch24BoundaryTheory Branch24BoundaryChunks
set_option autoImplicit false
set_option maxHeartbeats 2000000
attribute [local irreducible] boundaryCheck slice
theorem n224519 : cofactors.all (boundaryCheck 224519 17)=true := by
  apply all_of_slices
  intro i hi
  have hcases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by
    have hlt := List.mem_range.mp hi
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Branch24Boundary224519Part0.c0
  · exact Branch24Boundary224519Part0.c1
  · exact Branch24Boundary224519Part0.c2
  · exact Branch24Boundary224519Part0.c3
  · exact Branch24Boundary224519Part1.c4
  · exact Branch24Boundary224519Part1.c5
  · exact Branch24Boundary224519Part1.c6
  · exact Branch24Boundary224519Part1.c7
  · exact Branch24Boundary224519Part2.c8
  · exact Branch24Boundary224519Part2.c9
  · exact Branch24Boundary224519Part2.c10
  · exact Branch24Boundary224519Part2.c11
  · exact Branch24Boundary224519Part3.c12
  · exact Branch24Boundary224519Part3.c13
  · exact Branch24Boundary224519Part3.c14
  · exact Branch24Boundary224519Part3.c15
#print axioms n224519
theorem n235745 : cofactors.all (boundaryCheck 235745 16)=true := by
  apply all_of_slices
  intro i hi
  have hcases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by
    have hlt := List.mem_range.mp hi
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Branch24Boundary235745Part0.c0
  · exact Branch24Boundary235745Part0.c1
  · exact Branch24Boundary235745Part0.c2
  · exact Branch24Boundary235745Part0.c3
  · exact Branch24Boundary235745Part1.c4
  · exact Branch24Boundary235745Part1.c5
  · exact Branch24Boundary235745Part1.c6
  · exact Branch24Boundary235745Part1.c7
  · exact Branch24Boundary235745Part2.c8
  · exact Branch24Boundary235745Part2.c9
  · exact Branch24Boundary235745Part2.c10
  · exact Branch24Boundary235745Part2.c11
  · exact Branch24Boundary235745Part3.c12
  · exact Branch24Boundary235745Part3.c13
  · exact Branch24Boundary235745Part3.c14
  · exact Branch24Boundary235745Part3.c15
#print axioms n235745
theorem n384012 : cofactors.all (boundaryCheck 384012 16)=true := by
  apply all_of_slices
  intro i hi
  have hcases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by
    have hlt := List.mem_range.mp hi
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Branch24Boundary384012Part0.c0
  · exact Branch24Boundary384012Part0.c1
  · exact Branch24Boundary384012Part0.c2
  · exact Branch24Boundary384012Part0.c3
  · exact Branch24Boundary384012Part1.c4
  · exact Branch24Boundary384012Part1.c5
  · exact Branch24Boundary384012Part1.c6
  · exact Branch24Boundary384012Part1.c7
  · exact Branch24Boundary384012Part2.c8
  · exact Branch24Boundary384012Part2.c9
  · exact Branch24Boundary384012Part2.c10
  · exact Branch24Boundary384012Part2.c11
  · exact Branch24Boundary384012Part3.c12
  · exact Branch24Boundary384012Part3.c13
  · exact Branch24Boundary384012Part3.c14
  · exact Branch24Boundary384012Part3.c15
#print axioms n384012
theorem n647476 : cofactors.all (boundaryCheck 647476 17)=true := by
  apply all_of_slices
  intro i hi
  have hcases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by
    have hlt := List.mem_range.mp hi
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Branch24Boundary647476Part0.c0
  · exact Branch24Boundary647476Part0.c1
  · exact Branch24Boundary647476Part0.c2
  · exact Branch24Boundary647476Part0.c3
  · exact Branch24Boundary647476Part1.c4
  · exact Branch24Boundary647476Part1.c5
  · exact Branch24Boundary647476Part1.c6
  · exact Branch24Boundary647476Part1.c7
  · exact Branch24Boundary647476Part2.c8
  · exact Branch24Boundary647476Part2.c9
  · exact Branch24Boundary647476Part2.c10
  · exact Branch24Boundary647476Part2.c11
  · exact Branch24Boundary647476Part3.c12
  · exact Branch24Boundary647476Part3.c13
  · exact Branch24Boundary647476Part3.c14
  · exact Branch24Boundary647476Part3.c15
#print axioms n647476
theorem n1039710 : cofactors.all (boundaryCheck 1039710 20)=true := by
  apply all_of_slices
  intro i hi
  have hcases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by
    have hlt := List.mem_range.mp hi
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Branch24Boundary1039710Part0.c0
  · exact Branch24Boundary1039710Part0.c1
  · exact Branch24Boundary1039710Part0.c2
  · exact Branch24Boundary1039710Part0.c3
  · exact Branch24Boundary1039710Part1.c4
  · exact Branch24Boundary1039710Part1.c5
  · exact Branch24Boundary1039710Part1.c6
  · exact Branch24Boundary1039710Part1.c7
  · exact Branch24Boundary1039710Part2.c8
  · exact Branch24Boundary1039710Part2.c9
  · exact Branch24Boundary1039710Part2.c10
  · exact Branch24Boundary1039710Part2.c11
  · exact Branch24Boundary1039710Part3.c12
  · exact Branch24Boundary1039710Part3.c13
  · exact Branch24Boundary1039710Part3.c14
  · exact Branch24Boundary1039710Part3.c15
#print axioms n1039710
theorem n1787745 : cofactors.all (boundaryCheck 1787745 17)=true := by
  apply all_of_slices
  intro i hi
  have hcases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by
    have hlt := List.mem_range.mp hi
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Branch24Boundary1787745Part0.c0
  · exact Branch24Boundary1787745Part0.c1
  · exact Branch24Boundary1787745Part0.c2
  · exact Branch24Boundary1787745Part0.c3
  · exact Branch24Boundary1787745Part1.c4
  · exact Branch24Boundary1787745Part1.c5
  · exact Branch24Boundary1787745Part1.c6
  · exact Branch24Boundary1787745Part1.c7
  · exact Branch24Boundary1787745Part2.c8
  · exact Branch24Boundary1787745Part2.c9
  · exact Branch24Boundary1787745Part2.c10
  · exact Branch24Boundary1787745Part2.c11
  · exact Branch24Boundary1787745Part3.c12
  · exact Branch24Boundary1787745Part3.c13
  · exact Branch24Boundary1787745Part3.c14
  · exact Branch24Boundary1787745Part3.c15
#print axioms n1787745
end CollatzConjecture.Branch24BoundariesComplete


/-! All24 two-rise query budgets on the ENTIRE bounded three-free initial
cofactor branch, including every first and second fall and arbitrarily
many factors of3 in the original initial cofactor. The residual large-core
obligation is explicit. C4 normalization/source arithmetic and all original
Run/modular-order/Alick/Marshall/Mathlib authors retain their credits. -/
namespace CollatzConjecture.Branch24SmallCoreRows
open ThreeRiseArithmetic Branch24SignedLogTheory Branch24LogAtlas
open Branch24BoundaryTheory Branch24BoundaryChunks
open RapidRiseOrderTable
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
attribute [local irreducible] boundaryCheck

def tightQueries : List Query := [⟨224519,17⟩,⟨235745,16⟩,⟨384012,16⟩,⟨647476,17⟩,⟨1039710,20⟩,⟨1787745,17⟩]

theorem query_metadata_checked : queries.all (fun q=>decide
    (q.N≤exponentCeiling ∧ (q∈tightQueries ∨ 47≤q.K)))=true := by decide +kernel

theorem query_metadata (q : Query) (hq : q∈queries) :
    q.N≤exponentCeiling ∧ (q∈tightQueries ∨ 47≤q.K) :=
  of_decide_eq_true ((List.all_eq_true.mp query_metadata_checked) q hq)

theorem tight_checked (q : Query) (hq : q∈tightQueries) :
    cofactors.all (boundaryCheck q.N q.K)=true := by
  simp only [tightQueries,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Branch24BoundariesComplete.n224519
  · exact Branch24BoundariesComplete.n235745
  · exact Branch24BoundariesComplete.n384012
  · exact Branch24BoundariesComplete.n647476
  · exact Branch24BoundariesComplete.n1039710
  · exact Branch24BoundariesComplete.n1787745

theorem all_boundaries (q : Query) (hq : q∈queries) :
    cofactors.all (boundaryCheck q.N q.K)=true := by
  rcases (query_metadata q hq).2 with htight | hlarge
  · exact tight_checked q htight
  · exact List.all_eq_true.mpr (fun d _=>large_slack q.N q.K hlarge d)

/-- Every initial cofactor<=1023, all positive first and second falls. -/
theorem small_cofactor (q : Query) (hq : q∈queries)
    {a e b f x y z t : ℕ} (r₁ : Run a e x y) (r₂ : Run b f y z)
    (hx : x+1=2^a*t) (hs : x+1≤2^q.N) (ht : t≤1023) : a+b≤q.N+q.K := by
  obtain ⟨t',_,hto,hxt,_⟩ := run_quotient r₁
  have heqt : t'=t := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a)
    exact hxt.symm.trans hx
  subst t'
  obtain ⟨d,hd,hdt⟩ := exists_cofactor (Nat.odd_iff.mpr hto) ht
  apply checked_bound d hd r₁ r₂
  · simpa only [hdt] using hx
  · exact hs
  · exact (query_metadata q hq).1
  · exact (List.all_eq_true.mp (all_boundaries q hq)) d hd

/-- Known three-power predecessor normalization, adapted verbatim from C4's
CofactorThreeNormalization proof. The replacement need not lie on a cycle. -/
theorem normalize {a e x y c s : ℕ}
    (r : Run a e x y) (hx : x+1=2^a*(3^c*s)) :
    ∃ x' : ℕ,Run (a+c) e x' y ∧ x'+1=2^(a+c)*s ∧ x'≤x := by
  obtain ⟨t,hxt,hyt⟩ := r.quotient
  have ht : t=3^c*s := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a)
    exact hxt.symm.trans hx
  rw [ht] at hyt
  have hs : 0<s := by
    by_contra! hn
    have hz : s=0 := by omega
    simp [hz] at hx
  let x' : ℕ := 2^(a+c)*s-1
  have hx' : x'+1=2^(a+c)*s := by
    have hp : 0<(2:ℕ)^(a+c)*s := by positivity
    dsimp [x'];omega
  have hr : Run (a+c) e x' y := by
    refine ⟨by have:=r.apos;omega,r.epos,r.yodd,⟨s,hx',?_⟩⟩
    calc
      3^(a+c)*s=3^a*(3^c*s) := by rw [pow_add];ring
      _=2^e*y+1 := hyt
  have hp : (2:ℕ)^c≤3^c := by gcongr;norm_num
  have hl : (2:ℕ)^(a+c)*s≤2^a*(3^c*s) := by
    rw [pow_add,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right s hp)
  exact ⟨x',hr,hx',by omega⟩

/-- Complete bounded-three-free-core branch, without a bound on the power
of3 removed from the original initial cofactor. -/
theorem three_power_core (q : Query) (hq : q∈queries)
    {a e b f x y z c s : ℕ} (r₁ : Run a e x y) (r₂ : Run b f y z)
    (hx : x+1=2^a*(3^c*s)) (hs : x+1≤2^q.N) (hcore : s≤1023) :
    a+b≤q.N+q.K := by
  obtain ⟨x',hr,hx',hle⟩ := normalize r₁ hx
  have hbound := small_cofactor q hq hr r₂ hx' (by omega) hcore
  omega

def Remaining (q : Query) : Prop :=
  ∀ a e b f x y z t : ℕ,Run a e x y → Run b f y z →
    x+1=2^a*t → x+1≤2^q.N → ¬3∣t → 1023<t →
    (e≠1 ∨ y+1≠2^b) → a+b≤q.N+q.K

/-- The whole row now requires only a large three-free initial cofactor
outside the separately accepted first-fall-one/next-cofactor-one family. -/
theorem universal_of_remaining (q : Query) (hq : q∈queries) (remaining : Remaining q)
    {a e b f x y z : ℕ} (r₁ : Run a e x y) (r₂ : Run b f y z)
    (hs : x+1≤2^q.N) : a+b≤q.N+q.K := by
  obtain ⟨t,ht,_,hx,_⟩ := run_quotient r₁
  obtain ⟨c,s,hs3,hts⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.ne_of_gt ht) 3 (by decide)
  have hx3 : x+1=2^a*(3^c*s) := by simpa only [hts] using hx
  obtain ⟨x',hr,hx',hle⟩ := normalize r₁ hx3
  have hsource : x'+1≤2^q.N := by omega
  have hb : (a+c)+b≤q.N+q.K := by
    by_cases hcore : s≤1023
    · exact small_cofactor q hq hr r₂ hx' hsource hcore
    · by_cases he : e=1
      · by_cases hy : y+1=2^b
        · rw [he] at hr
          exact RapidRiseOrderTable.all_bounds q hq hr r₂ hy hsource
        · exact remaining (a+c) e b f x' y z s hr r₂ hx' hsource hs3 (by omega) (Or.inr hy)
      · exact remaining (a+c) e b f x' y z s hr r₂ hx' hsource hs3 (by omega) (Or.inl he)
  omega

#print axioms query_metadata_checked
#print axioms small_cofactor
#print axioms three_power_core
#print axioms universal_of_remaining
end CollatzConjecture.Branch24SmallCoreRows
