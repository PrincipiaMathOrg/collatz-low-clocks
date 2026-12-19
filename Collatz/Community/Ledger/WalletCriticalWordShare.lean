import Collatz.Community.Ledger.WalletCriticalDualPorts
import Collatz.Community.Ledger.WalletDifferentOriginal
namespace CollatzConjecture.WalletCriticalWordShare
open WalletCriticalSeeds
open WalletPairedWords (Arm val)
open PairedWalk (Win fraction armAfter after_val)
open WalletLadderWords (up)
local notation "T" => shortcutStep
noncomputable section
def normalized (b hi:Bool):Arm:=
  armAfter (bits b) (if hi then up (a b) else a b)
    (3^(trits b+(if hi then 2 else 0))) (by exact (by decide:Odd (3:ℕ)).pow)
theorem normalized_val (b hi:Bool) (v:ℕ):val (normalized b hi) v=
    T^[bits b] (if hi then up (raw b v) else raw b v):=by
  unfold normalized
  rw [after_val]
  congr 1
  cases b <;> cases hi <;> simp [raw,trits,bits,S,a,up] <;> omega
def landed (hi:Bool):Arm:=⟨if hi then 2 else 1,3^(127+(if hi then 1 else 0)),(by decide:Odd (3:ℕ)).pow⟩
theorem landed_val (hi:Bool) (v:ℕ):val (landed hi) v=(if hi then q 0 v else p 0 v):=by cases hi <;> rfl
theorem root_law (b:Bool):WalletFairTail.Law (fraction (normalized b false) (normalized b true)):=by
  apply WalletFairTail.compatible
  · refine ⟨shortcutOddCount (bits b) (up (a b))+2,shortcutOddCount (bits b) (a b),?_⟩
    simp only [normalized,armAfter,Bool.false_eq_true,↓reduceIte,Nat.add_zero,pow_add]
    ring
  · intro eq
    have u:=eq (r b)
    rw [normalized_val,normalized_val] at u
    simp only [Bool.false_eq_true,↓reduceIte] at u
    have extend:=congrArg (T^[j b-bits b]) u
    simp only [←Function.iterate_add_apply] at extend
    have le:bits b≤j b:=by cases b <;> decide
    rw [Nat.sub_add_cancel le,(initial b).1,(initial b).2.1] at extend
    contradiction
theorem landed_law : WalletFairTail.Law (fraction (landed false) (landed true)):=by
  apply WalletFairTail.ordered (k:=1)
  · change 3^(127+1)=3^1*(3^127:ℕ);rw [pow_succ];ring
  · intro eq;have e:=eq 0;change 1+3^127*0=2+3^128*0 at e;omega
theorem split_win (b:Bool) (d w:ℕ):Win (normalized b false) (normalized b true) (split b+d) (x b 0 w) ↔
    Win (landed false) (landed true) d w:=by
  unfold Win
  apply forall_congr';intro t
  rw [normalized_val,normalized_val,landed_val,landed_val]
  simp only [Bool.false_eq_true,↓reduceIte]
  have addr:x b 0 w+2^(split b+d)*t=x b 0 (w+2^d*t):=by unfold x;rw [pow_add];simp;ring
  have clk:split b+d+bits b=d+k b 0:=by cases b <;> simp [bits,split,k,j,rounds,extra] <;> omega
  rw [addr,←Function.iterate_add_apply,←Function.iterate_add_apply,clk]
  simp only [Function.iterate_add_apply (m:=d) (n:=k b 0)]
  exact Iff.of_eq (by rw [←parentRay, (owner_ends b 0 _).1,(owner_ends b 0 _).2])
theorem relative {f g:ℕ→ℝ} (F:WalletFairTail.Law f) (G:WalletFairTail.Law g) (e:ℕ) :
    ∃ δ:ℝ,0<δ ∧ ∀d:ℕ,0<d→δ*(1-f (e+d))≤(1-g d)/2^e:=by
  obtain ⟨_,b,_,bp,Fb⟩:=F.1
  obtain ⟨a,_,ap,_,Ga⟩:=G.1
  refine ⟨a/(2*b*2^e),by positivity,?_⟩
  intro d dp
  have u:=(Fb (e+d) (by omega)).2
  have v:=(Ga d dp).1
  have sd:0<d.sqrt:=Nat.sqrt_pos.mpr dp
  have sm:d.sqrt≤(e+d).sqrt:=Nat.sqrt_le_sqrt (by omega)
  have sm':(d.sqrt:ℝ)≤(Nat.sqrt (e+d):ℝ):=by exact_mod_cast sm
  have sp:(0:ℝ)<d.sqrt:=by exact_mod_cast sd
  have dd:(0:ℝ)<2^e:=by positivity
  push_cast at v
  have up:1-f (e+d)≤b/d.sqrt:=by
    apply (le_div_iff₀ sp).mpr
    by_cases nn:0≤1-f (e+d)
    · exact (mul_le_mul_of_nonneg_left sm' nn).trans (by simpa [mul_comm] using u)
    · nlinarith
  have lo:a/(2*d.sqrt)≤1-g d:=by
    apply (div_le_iff₀ (by positivity)).mpr
    have ge:(1:ℝ)≤d.sqrt:=by exact_mod_cast sd
    have nn:0≤1-g d:=by by_contra! bad;nlinarith [mul_neg_of_pos_of_neg (by positivity:0<(d.sqrt:ℝ)+1) bad]
    nlinarith [mul_nonneg (sub_nonneg.mpr ge) nn]
  calc
    _≤a/(2*b*2^e)*(b/d.sqrt):=mul_le_mul_of_nonneg_left up (by positivity)
    _=(a/(2*d.sqrt))/2^e:=by field_simp
    _≤_:=div_le_div_of_nonneg_right lo dd.le
theorem rescued (b:Bool) : ∃ δ:ℝ,0<δ ∧ ∀d:ℕ,0<d→
    δ*(1-fraction (normalized b false) (normalized b true) (split b+d))
      ≤ (1-fraction (landed false) (landed true) d)/2^(split b):=
  relative (root_law b) landed_law (split b)
#print axioms split_win
#print axioms rescued
end
end CollatzConjecture.WalletCriticalWordShare
