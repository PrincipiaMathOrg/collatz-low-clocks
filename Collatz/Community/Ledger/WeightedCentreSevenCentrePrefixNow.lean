import Collatz.Community.Ledger.WeightedCentreFixedPrefixSeedNow

namespace CollatzConjecture.WeightedCentreSevenCentrePrefixNow
open Function
open PreparedDebtConstructiveNow (S)
open WeightedCentreCompatibleSeedPhaseNow (prescribed_count)
set_option maxHeartbeats 6000000

/-- Eleven Pareto representative physical prefix maps for the seven distinct raw centres,
projected from the 100 previously pinned compatible prefix cases.
No search is performed in this certificate. -/
inductive Case where
  | r0 | r16 | r17 | r25 | r26 | r30 | r31 | r39 | r41 | r44 | r45
  deriving DecidableEq

def j : Case → ℕ
  | .r0 => 7
  | .r17 => 5
  | .r25 => 4
  | .r26 => 4
  | .r30 => 4
  | .r39 => 2
  | .r41 => 0
  | .r44 => 0
  | .r45 => 1
  | .r16 => 5
  | .r31 => 4

def k : Case → ℕ
  | .r0 => 7
  | .r17 => 1
  | .r25 => 2
  | .r26 => 1
  | .r30 => 0
  | .r39 => 2
  | .r41 => 1
  | .r44 => 0
  | .r45 => 0
  | .r16 => 1
  | .r31 => 0

def m : Case → ℕ
  | .r0 => 0
  | .r17 => 6
  | .r25 => 2
  | .r26 => 4
  | .r30 => 6
  | .r39 => 0
  | .r41 => 0
  | .r44 => 1
  | .r45 => 0
  | .r16 => 5
  | .r31 => 5

def l : Case → ℕ
  | .r0 => 0
  | .r17 => 2
  | .r25 => 0
  | .r26 => 1
  | .r30 => 2
  | .r39 => 0
  | .r41 => 1
  | .r44 => 1
  | .r45 => 0
  | .r16 => 1
  | .r31 => 1

def o : Case → ℕ
  | .r0 => 4
  | .r17 => 2
  | .r25 => 1
  | .r26 => 1
  | .r30 => 1
  | .r39 => 0
  | .r41 => 0
  | .r44 => 0
  | .r45 => 0
  | .r16 => 2
  | .r31 => 1

def p : Case → ℕ
  | .r0 => 5
  | .r17 => 1
  | .r25 => 2
  | .r26 => 1
  | .r30 => 0
  | .r39 => 2
  | .r41 => 1
  | .r44 => 0
  | .r45 => 0
  | .r16 => 1
  | .r31 => 0

def rho : Case → ℕ
  | .r0 => 1
  | .r17 => 2
  | .r25 => 1
  | .r26 => 1
  | .r30 => 4
  | .r39 => 1
  | .r41 => 1
  | .r44 => 2
  | .r45 => 1
  | .r16 => 1
  | .r31 => 2

def C : Case → ℕ
  | .r0 => 8
  | .r17 => 9
  | .r25 => 4
  | .r26 => 5
  | .r30 => 13
  | .r39 => 4
  | .r41 => 5
  | .r44 => 7
  | .r45 => 10
  | .r16 => 5
  | .r31 => 7

def h : Case → ℕ
  | .r0 => 7
  | .r17 => 0
  | .r25 => 2
  | .r26 => 0
  | .r30 => 0
  | .r39 => 2
  | .r41 => 0
  | .r44 => 0
  | .r45 => 1
  | .r16 => 0
  | .r31 => 0

def bL : Case → ℕ
  | .r0 => 1
  | .r17 => 1
  | .r25 => 1
  | .r26 => 7
  | .r30 => 7
  | .r39 => 1
  | .r41 => 5
  | .r44 => 7
  | .r45 => 5
  | .r16 => 5
  | .r31 => 5

def bU : Case → ℕ
  | .r0 => 7
  | .r17 => 7
  | .r25 => 1
  | .r26 => 5
  | .r30 => 1
  | .r39 => 1
  | .r41 => 5
  | .r44 => 1
  | .r45 => 7
  | .r16 => 5
  | .r31 => 1

def SL : Case → ℕ
  | .r0 => 520
  | .r17 => 40
  | .r25 => 8
  | .r26 => 8
  | .r30 => 8
  | .r39 => 0
  | .r41 => 0
  | .r44 => 0
  | .r45 => 0
  | .r16 => 40
  | .r31 => 8

def SU : Case → ℕ
  | .r0 => 319
  | .r17 => 1
  | .r25 => 5
  | .r26 => 1
  | .r30 => 0
  | .r39 => 5
  | .r41 => 1
  | .r44 => 0
  | .r45 => 0
  | .r16 => 1
  | .r31 => 0

def lcoef : Case → ℕ
  | .r0 => 648
  | .r17 => 288
  | .r25 => 192
  | .r26 => 192
  | .r30 => 192
  | .r39 => 256
  | .r41 => 1024
  | .r44 => 1024
  | .r45 => 512
  | .r16 => 288
  | .r31 => 192

def lconst : Case → ℕ
  | .r0 => 80
  | .r17 => 35
  | .r25 => 23
  | .r26 => 23
  | .r30 => 23
  | .r39 => 30
  | .r41 => 120
  | .r44 => 120
  | .r45 => 60
  | .r16 => 35
  | .r31 => 23

def ucoef : Case → ℕ
  | .r0 => 1944
  | .r17 => 1536
  | .r25 => 2304
  | .r26 => 1536
  | .r30 => 1024
  | .r39 => 2304
  | .r41 => 1536
  | .r44 => 1024
  | .r45 => 1024
  | .r16 => 1536
  | .r31 => 1024

def uconst : Case → ℕ
  | .r0 => 236
  | .r17 => 185
  | .r25 => 278
  | .r26 => 185
  | .r30 => 123
  | .r39 => 278
  | .r41 => 185
  | .r44 => 123
  | .r45 => 123
  | .r16 => 185
  | .r31 => 123

def zcoef : Case → ℕ
  | .r0 => 8
  | .r17 => 2048
  | .r25 => 256
  | .r26 => 1024
  | .r30 => 4096
  | .r39 => 256
  | .r41 => 1024
  | .r44 => 2048
  | .r45 => 512
  | .r16 => 1024
  | .r31 => 2048

def zconst : Case → ℕ
  | .r0 => 1
  | .r17 => 249
  | .r25 => 31
  | .r26 => 125
  | .r30 => 493
  | .r39 => 31
  | .r41 => 125
  | .r44 => 247
  | .r45 => 65
  | .r16 => 125
  | .r31 => 247

def shiftL : Case → ℕ
  | .r0 => 0
  | .r17 => 0
  | .r25 => 0
  | .r26 => 0
  | .r30 => 0
  | .r39 => 0
  | .r41 => 0
  | .r44 => 0
  | .r45 => 0
  | .r16 => 0
  | .r31 => 0

def shiftU : Case → ℕ
  | .r0 => 0
  | .r17 => 0
  | .r25 => 0
  | .r26 => 0
  | .r30 => 0
  | .r39 => 0
  | .r41 => 0
  | .r44 => 0
  | .r45 => 1
  | .r16 => 0
  | .r31 => 0

def wL : Case → List Bool
  | .r0 => [false, false, false, true, true, true, true]
  | .r17 => [false, false, false, true, true]
  | .r25 => [false, false, false, true]
  | .r26 => [false, false, false, true]
  | .r30 => [false, false, false, true]
  | .r39 => [false, false]
  | .r41 => []
  | .r44 => []
  | .r45 => [false]
  | .r16 => [false, false, false, true, true]
  | .r31 => [false, false, false, true]

def wU : Case → List Bool
  | .r0 => [true, true, false, true, true, false, true]
  | .r17 => [true]
  | .r25 => [true, true]
  | .r26 => [true]
  | .r30 => []
  | .r39 => [true, true]
  | .r41 => [true]
  | .r44 => []
  | .r45 => []
  | .r16 => [true]
  | .r31 => []


theorem word_data (c : Case) :
    (wL c).length=j c ∧ (wU c).length=k c ∧
    (wL c).count true=o c ∧ (wU c).count true=p c ∧
    S (wL c)=SL c ∧ S (wU c)=SU c := by
  cases c <;> decide +kernel

def L (c : Case) (z : ℕ) : ℕ := lcoef c*z+lconst c
def U (c : Case) (z : ℕ) : ℕ := ucoef c*z+uconst c
def Z (c : Case) (z : ℕ) : ℕ := zcoef c*z+zconst c

theorem physical_prefix (c : Case) (z : ℕ) :
    shortcutStep^[j c] (1024*z+120)=L c z ∧
    shortcutOddCount (j c) (1024*z+120)=o c ∧
    shortcutStep^[k c] (1024*z+123)=U c z ∧
    shortcutOddCount (k c) (1024*z+123)=p c := by
  obtain ⟨hl,hu,cl,cu,sl,su⟩ := word_data c
  have el : 3^(wL c).count true*(1024*z+120)+S (wL c)=
      2^(wL c).length*L c z := by
    rw [cl,sl,hl]
    cases c <;> norm_num [o,SL,j,L,lcoef,lconst] <;> ring
  have eu : 3^(wU c).count true*(1024*z+123)+S (wU c)=
      2^(wU c).length*U c z := by
    rw [cu,su,hu]
    cases c <;> norm_num [p,SU,k,U,ucoef,uconst] <;> ring
  have il := shortcutIterate_of_prescribedWord el
  have iu := shortcutIterate_of_prescribedWord eu
  have pl := prescribed_count el
  have pu := prescribed_count eu
  rw [hl] at il pl
  rw [hu] at iu pu
  rw [cl] at pl
  rw [cu] at pu
  exact ⟨il,pl,iu,pu⟩

theorem centred (c : Case) (z : ℕ) :
    0<Z c z ∧
    rho c*(1024*z+120)+C c=2^(h c)*Z c z ∧
    2^(m c)*L c z+bL c=2^(shiftL c)*3^(o c)*Z c z ∧
    2^(l c)*U c z+bU c=2^(shiftU c)*3^(p c)*Z c z := by
  cases c <;> norm_num [rho,C,h,Z,zcoef,zconst,m,l,L,U,
    lcoef,lconst,ucoef,uconst,bL,bU,shiftL,shiftU,o,p] <;> omega

theorem data (c : Case) :
    j c≤10 ∧ k c≤10 ∧ o c≤4 ∧ p c≤6 ∧
    (bL c=1 ∨ bL c=5 ∨ bL c=7) ∧
    (bU c=1 ∨ bU c=5 ∨ bU c=7) ∧
    Nat.Coprime 3 (rho c) := by
  cases c <;> decide +kernel

/-- Two distinct rational centres cannot occupy the same raw phase at
depth at least four. This is a constant determinant check, not a grade search. -/
theorem disjoint_centres (c d : Case) (x R Q : ℕ)
    (hR : 4≤R) (hQ : 4≤Q)
    (hc : 3^R∣rho c*x+C c) (hd : 3^Q∣rho d*x+C d) :
    rho c*C d=rho d*C c := by
  have pow4 (a : ℕ) (ha : 4≤a) : (81:ℕ)∣3^a := by
    refine ⟨3^(a-4),?_⟩
    calc
      (3:ℕ)^a=3^(4+(a-4)) := congrArg (fun k : ℕ => (3:ℕ)^k) (by omega)
      _ = 81*3^(a-4) := by rw [pow_add];norm_num
  obtain ⟨u,hu⟩ := (pow4 R hR).trans hc
  obtain ⟨v,hv⟩ := (pow4 Q hQ).trans hd
  cases c <;> cases d <;> norm_num [rho,C] at hu hv ⊢ <;> omega

#print axioms word_data
#print axioms physical_prefix
#print axioms centred
#print axioms data
#print axioms disjoint_centres
end CollatzConjecture.WeightedCentreSevenCentrePrefixNow
