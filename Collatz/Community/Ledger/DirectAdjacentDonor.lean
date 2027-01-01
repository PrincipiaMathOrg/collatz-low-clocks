import Collatz.Community.Ledger.MersenneNamedReceipt
namespace CollatzConjecture.DirectAdjacentDonor
open Function MixedNamedEvenHelper TriplingNineStackedThree EvenCoverActualParent
open MersenneFiveWords (val normal)
open private ok follow from Collatz.Community.Ledger.MersenneFiveWords
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

def base (q : ℕ) := 2^24*(19183+59049*q)
def gate (q : ℕ) := 25115182939+77309411328*q
private def small : MersenneFiveWords.Form := (25115182939,77309411328)
private def high : MersenneFiveWords.Form := (226036646450,695784701952)
private def near : MersenneFiveWords.Form := (10057416703,30958682112)
private def far : MersenneFiveWords.Form := (40229666815,123834728448)

theorem exact (q : ℕ) : 6561*(gate q)+15557=512*base q ∧
    0<gate q ∧ gate q<base q-12 ∧ gate q%1152=91 := by
  unfold gate base;omega

theorem coordinate (u : ℕ) : ∃ q,(2:ℕ)^(a (9*(1+729*u)))=base q := by
  let e:=a (9*(1+729*u))
  have start : (2:ℕ)^800 ≡ 19183 [MOD 59049] := by decide +kernel
  have periodic : (2:ℕ)^39366 ≡ 1 [MOD 59049] := by
    change 2^39366%59049=1%59049
    rw [←Nat.powMod_def];decide +kernel
  have ex : e-24=800+39366*u := by unfold e a;omega
  have phase : (2:ℕ)^(e-24) ≡ 19183 [MOD 59049] := by
    rw [ex,pow_add,pow_mul];simpa using start.mul (periodic.pow u)
  let q:=2^(e-24)/59049
  have coeff:=Nat.mod_add_div (2^(e-24)) 59049
  change 2^(e-24)%59049=19183%59049 at phase
  rw [Nat.mod_eq_of_lt (by decide : 19183<59049)] at phase
  rw [phase] at coeff
  use q
  change 2^e=base q
  have split : e=24+(e-24) := by unfold e a;omega
  calc _=2^(24+(e-24)) := congrArg (fun n:ℕ=>2^n) split
       _=base q := by rw [pow_add];unfold base q;rw [coeff]

theorem edge {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (q : ℕ)
    (donor : P (gate q) ↔ P (9*gate q-1)) : P (base q/32-1) ↔ P (base q/8-1) := by
  have first:=follow inv q small far 12 0 (by decide +kernel)
  have last:=follow inv q high near 15 1 (by decide +kernel)
  have f : val q far=base q/8-1 := by unfold far base val;omega
  have n : val q near=base q/32-1 := by unfold near base val;omega
  have g : val q small=gate q := rfl
  have h : val q high=9*gate q-1 := by unfold high gate val;omega
  rw [f,g] at first;rw [n,h] at last
  exact last.symm.trans (donor.symm.trans first)

theorem actual {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (B (9*(1+729*u)))) :
    IndependentParentFrontier.Q P (c (9*(1+729*u))) := by
  let j:=9*(1+729*u)
  obtain ⟨q,hq⟩:=coordinate u
  change (2:ℕ)^(a j)=base q at hq
  obtain ⟨_,pos,sm,ph⟩:=exact q
  have nr : normal (gate q) := by
    right;refine ⟨by omega,?_,by omega⟩
    rintro ⟨z,f⟩;norm_num at f;omega
  have hb : B j=base q-12 := by unfold B;rw [hq]
  have d:=below (gate q) pos (by omega) (by
    rw [MersenneAdjacentPrice.exact_fee nr,MixedPhysicalMember.price,hb];omega)
  have h:=edge inv q d
  have shift (k : ℕ) (le : k≤a j) : base q/2^k=2^(a j-k) := by
    have e : base q=2^(a j-k)*2^k := by rw [←pow_add,Nat.sub_add_cancel le,hq]
    rw [e,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  change P (base q/2^5-1) ↔ P (base q/2^3-1) at h
  rw [shift 5 (by unfold a;omega),shift 3 (by unfold a;omega)] at h
  have adj:=TriplingProfile214MersennePurchase.odd_mersenne_successor
    (TriplingProfile214LowFive.ordinary_of_hp inv) (a j-5) (by unfold a;omega)
  rw [show a j-5+1=a j-4 by unfold a;omega] at adj
  exact (MersenneAdjacentPrice.source inv (1+729*u) below).mpr (adj.symm.trans h)

#print axioms coordinate
#print axioms edge
#print axioms actual
end CollatzConjecture.DirectAdjacentDonor
