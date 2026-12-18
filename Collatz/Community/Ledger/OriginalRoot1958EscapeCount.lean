import Collatz.Reduction
import Collatz.Community.Ledger.OriginalOneArmMoment
import Collatz.Community.Ledger.OriginalMiddleShieldArithmetic
namespace CollatzConjecture.OriginalRoot1958EscapeCount
open Finset
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

def buyer : Form:=⟨256978,497664⟩
def arm (t : ℕ):=823259+1594323*t
theorem eleven (t : ℕ) : shortcutStep^[11] (9*value buyer t-1)=arm t :=by
  have x:=endpoint_value (upper buyer) 11 t (by decide)
  rw [upper_value _ _ (by decide)] at x
  have sh : endpoint (upper buyer) 11=⟨823259,1594323⟩ :=by decide_cbv
  rw [x,sh];rfl

def misses (H start : ℕ) := (range (2^H)).filter fun i=>
  2*value buyer (start+i)<shortcutStep^[H] (arm (start+i))

private theorem large {H t : ℕ} (size : 2^H≤t)
    (miss : 2*value buyer t<shortcutStep^[H] (arm t)) :
    2^H≤4*3^shortcutOddCount H (arm t) :=by
  have bpos : 0<value buyer t :=by change 0<256978+497664*t;omega
  have cost : 2^H≤value buyer t :=by change _≤256978+497664*t;omega
  have xcost : arm t≤4*value buyer t :=by unfold arm;change 823259+1594323*t≤4*(256978+497664*t);omega
  have err : 3^H≤2^H*value buyer t :=by
    calc
      3^H ≤ 4^H :=Nat.pow_le_pow_left (by decide) _
      _ = 2^H*2^H :=by rw [←mul_pow];rfl
      _ ≤ _ :=Nat.mul_le_mul_left _ cost
  have aff:=(shortcutIterate_add_one_bounds H (arm t)).2
  rw [shortcutSlope_eq_three_pow] at aff
  have hi:=Nat.mul_le_mul_left (2^H) miss.le
  have fair:=Nat.mul_le_mul_left (3^shortcutOddCount H (arm t)) xcost
  have extra:=Nat.mul_le_mul_left (2^H) (Nat.le_succ (shortcutStep^[H] (arm t)))
  have combined:=(hi.trans (extra.trans aff)).trans (Nat.add_le_add fair err)
  apply Nat.le_of_mul_le_mul_right _ bpos
  nlinarith only [combined]

theorem bound {H start : ℕ} (size : (2 : ℕ)^H ≤ start) :
    15^H*(misses H start).card≤2*29^H :=by
  let M:=2^H
  let id (v : ℕ) :=arm (start+v)%M
  have gcd : M.Coprime 1594323 :=(show (2:ℕ).Coprime 1594323 by decide).pow_left _
  have cnt : (misses H start).card≤(OriginalOneArmMoment.rare H).card :=by
    apply card_le_card_of_injOn id
    · intro v hv
      obtain ⟨_,bad⟩:=mem_filter.mp hv
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
      change 2^H≤4*3^shortcutOddCount H (arm (start+v)%2^H)
      rw [shortcutOddCount_mod_pow]
      exact large (by omega) bad
    · intro v hv w hw eq
      have l:=(mem_range.mp (mem_filter.mp hv).1)
      have r:=(mem_range.mp (mem_filter.mp hw).1)
      have cong : arm (start+v) ≡ arm (start+w) [MOD M] :=eq
      unfold arm at cong
      have shifted:=(Nat.ModEq.add_left_cancel' 823259 cong).cancel_left_of_coprime gcd
      have rest:=Nat.ModEq.add_left_cancel' start shifted
      simpa only [M,Nat.ModEq,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r] using rest
  exact (Nat.mul_le_mul_left _ cnt).trans (OriginalOneArmMoment.bound H)

theorem receipt {H start v : ℕ} (inside : v<2^H) (hit : v∉misses H start) :
    0<shortcutStep^[H+11] (9*value buyer (start+v)-1) ∧
    shortcutStep^[H+11] (9*value buyer (start+v)-1)≤2*value buyer (start+v) :=by
  rw [Function.iterate_add_apply,eleven]
  refine ⟨?_,?_⟩
  · obtain ⟨i,hi⟩:=exists_collatzIterate_eq_shortcutIterate H (arm (start+v))
    rw [←hi];exact iterate_collatzStep_pos (by unfold arm;omega) i
  · by_contra! fail
    exact hit (mem_filter.mpr ⟨mem_range.mpr inside,fail⟩)
#print axioms bound
#print axioms receipt
end CollatzConjecture.OriginalRoot1958EscapeCount
