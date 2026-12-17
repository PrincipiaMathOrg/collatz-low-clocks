import Collatz.Community.Ledger.WalletOptimalSlopes
namespace CollatzConjecture.WalletOptimalRoots
open WalletWholeH1 (low high)
open WalletOptimalPruning (Slot)
open WalletWholePairDepth (Both)
open WalletCashSlope (tube Pass)
open private shift_slot from Collatz.Community.Ledger.WalletOptimalPruning
set_option exponentiation.threshold 8000
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
def Root (q : ℕ) :=∃ C,C∈[266,356,820] ∧ 2^2138∣81*low q+C
private theorem affine (q C : ℕ) : 81*low q+C=59049*q+(8667+C):=by dsimp [low];ring
private theorem recover {q C r : ℕ} (hit : 2^2138∣81*low q+C) (small : r<65536)
    (base : 65536∣81*low r+C) (slot : Slot r C) : Slot q C :=by
  have d : (65536:ℕ)∣81*low q+C:=(pow_dvd_pow 2 (by decide : 16 ≤ 2138)).trans hit
  have eq:=d.modEq_zero_nat.trans base.modEq_zero_nat.symm
  rw [affine,affine] at eq
  have same := Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.gcd 65536 59049=1)
    (Nat.ModEq.add_right_cancel' (8667+C) eq)
  have part:=Nat.mod_add_div q 65536
  rw [Nat.mod_eq_of_modEq same small] at part
  exact (congrArg (fun n=>Slot n C) part).mp (shift_slot slot (q/65536))
theorem index {q C : ℕ} (mem : C∈[266,356,820]) (hit : 2^2138∣81*low q+C) : Slot q C :=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact recover (r:=13347) hit (by decide) (by decide_cbv) (by decide_cbv)
  · exact recover (r:=52313) hit (by decide) (by decide_cbv) (by decide_cbv)
  · exact recover (r:=9993) hit (by decide) (by decide_cbv) (by decide_cbv)
private theorem equal_slope (k u : ℕ) : shortcutSlope k (2^k*u)=1:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    have z : 2^(k+1)*u=2*(2^k*u):=by rw [pow_succ];ring
    have ev : Even (2*(2^k*u)):=⟨2^k*u,by ring⟩
    rw [z,shortcutSlope,ite_eq_left ev,Nat.one_mul,shortcutStep,ite_eq_left ev,
      show 2*(2^k*u)/2=2^k*u by omega];exact ih
private theorem finish {x u S : ℕ} (eq : shortcutStep^[16] x=2^2122*u) (p : shortcutSlope 16 x=S) :
    shortcutSlope 2138 x=S:=by
  rw [show 2138=16+2122 by decide,WalletProfileSlopes.product,p,eq,equal_slope,Nat.mul_one]
theorem sufficient {q : ℕ} (root : Root q) : Pass false q 2138 ∧ Pass true q 2138 :=by
  obtain ⟨C,used,hit⟩:=root
  obtain ⟨sl,sh,both,fee⟩:=index used hit
  obtain ⟨u,w⟩:=hit
  have mid : shortcutStep^[16] (low q)=2^2122*u:=by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<65536)
    rw [fee,w,←Nat.mul_assoc,show (65536:ℕ)*2^2122=2^2138 by decide +kernel]
  have l:=finish mid sl;have h:=finish (both.symm.trans mid) sh
  change WalletSuffixKernel.M*(shortcutSlope 2138 (low q)*729)<576*2^2138 ∧
    WalletSuffixKernel.M*(shortcutSlope 2138 (high q)*6561)<576*2^2138
  rw [l,h];decide +kernel
theorem exact {d : ℕ} (lowD : 2138 ≤ d) (highD : d ≤ 2139) (seed m : ℕ) (odd : Odd m) :
    (∃ K H,∀ n,K ≤ n → Both (tube seed d m n) H) ↔ Root seed :=by
  rw [WalletClassCharacterization.pair_iff _ _ _ odd]
  constructor
  · rintro ⟨⟨i,li,l⟩,⟨j,lj,r⟩⟩
    obtain ⟨C,mem,_,hit⟩:=WalletOptimalSlopes.necessary (li.trans highD) (lj.trans highD) l r
    exact ⟨C,mem,hit⟩
  · intro ok;exact ⟨⟨2138,lowD,(sufficient ok).1⟩,⟨2138,lowD,(sufficient ok).2⟩⟩
#print axioms exact
end CollatzConjecture.WalletOptimalRoots
