import Collatz.Ledger.ShortcutOddCountMoment

namespace CollatzConjecture.TernaryDonorWords
open Function
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 22000

structure Strip where
  base : ℕ
  span : ℕ
  seed : ℕ
  delta : ℕ
  clocks : ℕ
  modulus : ℕ
  phase : ℕ
  index : ℕ
  deriving DecidableEq

def strips : List Strip := [⟨7444,7776,4411,4608,7,27,25,25⟩,
 ⟨19252,23328,15211,18432,9,81,14,66⟩,
 ⟨89524,209952,62875,147456,12,729,154,310⟩,
 ⟨27316,629856,25579,589824,14,2187,46,94⟩,
 ⟨555220,629856,519931,589824,14,2187,1084,1927⟩,
 ⟨623188,629856,583579,589824,14,2187,2156,2163⟩]

def primary : Strip := ⟨7444,7776,4411,4608,7,27,25,25⟩
theorem primary_mem : primary∈strips := by decide +kernel

private theorem cases_strip {s : Strip} (h : s∈strips) : s=⟨7444,7776,4411,4608,7,27,25,25⟩ ∨ s=⟨19252,23328,15211,18432,9,81,14,66⟩ ∨ s=⟨89524,209952,62875,147456,12,729,154,310⟩ ∨ s=⟨27316,629856,25579,589824,14,2187,46,94⟩ ∨ s=⟨555220,629856,519931,589824,14,2187,1084,1927⟩ ∨ s=⟨623188,629856,583579,589824,14,2187,2156,2163⟩ := by simpa [strips] using h

def source (s : Strip) (i : ℕ) := s.base+s.span*i
def donor (s : Strip) (i : ℕ) := s.seed+s.delta*i

private theorem affine (k n d i : ℕ) (div : 2^k ∣ d) :
    shortcutStep^[k] (n+d*i)=shortcutStep^[k] n+(shortcutSlope k n*(d/2^k))*i := by
  have eq:=Nat.div_mul_cancel div
  have shape : d*i=2^k*((d/2^k)*i) := by
    calc d*i=(d/2^k*2^k)*i := congrArg (fun z => z*i) eq.symm
         _ = _ := by ring
  rw [shape,shortcutIterate_add_pow];ring

private theorem words {s : Strip} (mem : s∈strips) :
    2^s.clocks ∣ s.delta ∧ 2^3 ∣ s.span ∧ 2^(s.clocks+1) ∣ 9*s.delta ∧ 2^4 ∣ 9*s.span ∧
    shortcutStep^[s.clocks] s.seed=shortcutStep^[3] s.base ∧
    shortcutSlope s.clocks s.seed*(s.delta/2^s.clocks)=shortcutSlope 3 s.base*(s.span/2^3) ∧
    shortcutStep^[s.clocks+1] (9*s.seed-1)=shortcutStep^[4] (9*s.base-1) ∧
    shortcutSlope (s.clocks+1) (9*s.seed-1)*(9*s.delta/2^(s.clocks+1))=
      shortcutSlope 4 (9*s.base-1)*(9*s.span/2^4) := by
  rcases cases_strip mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem positive {s : Strip} (mem : s∈strips) : 0<s.base ∧ 0<s.seed := by
  rcases cases_strip mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem contacts {s : Strip} (mem : s∈strips) (i : ℕ) :
    shortcutStep^[s.clocks] (donor s i)=shortcutStep^[3] (source s i) ∧
      shortcutStep^[s.clocks+1] (9*donor s i-1)=shortcutStep^[4] (9*source s i-1) := by
  obtain ⟨dl,bl,du,bu,eq1,c1,eq2,c2⟩:=words mem
  obtain ⟨bp,cp⟩:=positive mem
  have upper (n d : ℕ) (p : 0<n) : 9*(n+d*i)-1=9*n-1+(9*d)*i := by
    rw [Nat.mul_add,Nat.mul_assoc];omega
  unfold donor source
  rw [upper _ _ cp,upper _ _ bp,affine _ _ _ _ dl,affine _ _ _ _ bl,
    affine _ _ _ _ du,affine _ _ _ _ bu,eq1,c1,eq2,c2]
  exact ⟨rfl,rfl⟩

theorem prices {s : Strip} (mem : s∈strips) (i : ℕ) :
    donor s i%144=91 ∧ donor s i%128≠43 ∧ source s i%288=244 ∧ donor s i<source s i := by
  rcases cases_strip mem with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold donor source <;> dsimp only <;> omega

theorem primary_cost (i : ℕ) : 81000*donor primary i<60831*source primary i := by
  unfold donor source primary;dsimp only;omega

theorem positions {s : Strip} (mem : s∈strips) (i : ℕ) :
    source s i=244+288*(s.index+s.modulus*i) := by
  rcases cases_strip mem with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold source <;> dsimp only <;> omega

/-- The six strips occupy distinct indices modulo 2187. -/
theorem score : ((List.range 2187).filter fun q => strips.any fun s => q%s.modulus=s.index).length=114 := by
  decide +kernel

#print axioms contacts
#print axioms prices
#print axioms primary_cost
#print axioms score
end CollatzConjecture.TernaryDonorWords
