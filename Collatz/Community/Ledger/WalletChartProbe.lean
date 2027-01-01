import Collatz.Community.Ledger.WalletChartPrefixLift
namespace CollatzConjecture.WalletChartProbe
open WalletCriticalSampleCheck (Row axis S)
open WalletChartNaturalPrice (W)
open WalletChartNaturalPorts (slope owner)
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount

def run : ℕ→ℕ→ℕ→ℕ×ℕ
  | 0,c,p => (c,p)
  | i+1,c,p => if c%2=0 then run i (c/2) p else run i ((3*c+1)/2) (3*p)
theorem run_eq (i c p:ℕ):run i c p=(T^[i] c,p*3^(O i c)):=by
  induction i generalizing c p with
  | zero=>simp [run,shortcutOddCount]
  | succ i ih=>
    by_cases e:Even c
    · have bit:=Nat.even_iff.mp e
      simp [run,bit,ih,Function.iterate_succ_apply,shortcutOddCount,shortcutStep,e]
    · have bit:¬c%2=0:=fun h=>e (Nat.even_iff.mpr h)
      simp [run,bit,ih,Function.iterate_succ_apply,shortcutOddCount,shortcutStep,e,pow_succ]
      ring

def region : Bool→Row | false=>.r40 | true=>.k24
def depth:Bool→Bool→ℕ
  | false,false=>273 | false,true=>244 | true,false=>228 | true,true=>315
def root:Bool→ℕ | false=>0 | true=>1
def clocks (a l:Bool) (g:ℕ):ℕ:=depth a l+(WalletPumpedContacts.clock (region a)+30-g)
def stride:Bool→ℕ | false=>3^9 | true=>3^11
def donor (a l:Bool) (g d:ℕ):ℕ:=(W*axis (region a) (root l)+d)/2^g
def good (a l b:Bool) (g d:ℕ):Bool:=
  let z:=region a
  let i:=clocks a l g
  let c:=donor a l g d
  let seed:=run i c 1
  decide (2^g*c=W*axis z (root l)+d ∧ 2^g*(2^i*stride a)=W*S z*2^(depth a l) ∧
    W*S z*seed.2*owner z b (root l) ≤ 2^g*slope z b*2^i*seed.1)
def page (a l:Bool) (g:ℕ):Bool:=
  let e:=WalletChartFaultTables.entry (region a) g
  (List.range e.2.2).all fun k=>[false,true].all fun b=>good a l b g (e.1+e.2.1*k)

theorem find {a l g d} (ok:page a l g=true) (mem:WalletChartFaultTables.Mem (region a) g d)
    (b:Bool):good a l b g d=true:=by
  let e:=WalletChartFaultTables.entry (region a) g
  obtain ⟨lo,modulus,upper⟩:=mem
  change e.1≤d at lo
  change (d-e.1)%e.2.1=0 at modulus
  change d<e.1+e.2.1*e.2.2 at upper
  obtain ⟨k,eq⟩:=Nat.dvd_of_mod_eq_zero modulus
  have val:d=e.1+e.2.1*k:=by omega
  have small:k<e.2.2:=Nat.lt_of_mul_lt_mul_left (by omega:e.2.1*k<e.2.1*e.2.2)
  have hit:=List.all_eq_true.mp ok k (List.mem_range.mpr small)
  have fin:b∈[false,true]:=by cases b <;> simp
  rw [val];exact List.all_eq_true.mp hit b fin

theorem exclude {a l b g d t j h k u}
    (yes:good a l b g d=true)
    (pair:WalletChartNaturalPrice.Match (region a) b (root l+2^(depth a l)*t) j h k (u:ℕ))
    (fit:WalletChartAllMembers.Funded (region a) b j h k g) (time:clocks a l g≤20+j):
    2^g*WalletLadderWords.C u≠W*axis (region a) (root l+2^(depth a l)*t)+d:=by
  simp only [good,run_eq,one_mul,decide_eq_true_eq] at yes
  exact WalletChartPrefixLift.excludes yes.1 yes.2.1 yes.2.2 pair fit time

#print axioms exclude
end CollatzConjecture.WalletChartProbe
