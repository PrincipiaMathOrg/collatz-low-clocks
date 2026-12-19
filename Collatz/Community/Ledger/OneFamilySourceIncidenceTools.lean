import Collatz.Community.Ledger.OneFamilySourcePathReduction
import Mathlib.Tactic.LinearCombination

namespace CollatzConjecture.OneFamilySourceIncidenceTools

open OneFamilySourcePathReduction (Live)
open TriplingOneFamilySparseRequests (drops drops_mono)

theorem intersection (t u b db c dc firstT firstU p v g : ℕ) (a e : ℤ)
    (line : b+db*t=c+dc*u) (origin : b+db*firstT=c+dc*firstU)
    (dbs : db=g*p) (dcs : dc=g*v) (bez : a*(p:ℤ)+e*(v:ℤ)=1)
    (positive : 0<g) (small : firstU<p) :
    ∃ k : ℕ, t=firstT+v*k ∧ u=firstU+p*k := by
  have eq : g*p*t+g*v*firstU=g*v*u+g*p*firstT := by
    rw [←dbs,←dcs]
    omega
  have eq' : g*(p*t+v*firstU)=g*(v*u+p*firstT) := by simpa only [Nat.mul_add,Nat.mul_assoc] using eq
  have y := Nat.eq_of_mul_eq_mul_left positive eq'
  have iz : (p:ℤ)*t+(v:ℤ)*firstU=(v:ℤ)*u+(p:ℤ)*firstT := by exact_mod_cast y
  let k := a*((u:ℤ)-firstU)+e*((t:ℤ)-firstT)
  have tu : (t:ℤ)=firstT+v*k := by
    dsimp only [k]
    linear_combination a*iz+((firstT:ℤ)-t)*bez
  have uu : (u:ℤ)=firstU+p*k := by
    dsimp only [k]
    linear_combination (-e)*iz+((firstU:ℤ)-u)*bez
  have kp : 0≤k := by
    by_contra! neg
    have le := mul_le_mul_of_nonneg_left (show k≤ -1 by omega) (Int.natCast_nonneg p)
    rw [mul_neg_one] at le
    omega
  refine ⟨k.toNat, ?_, ?_⟩
  · exact_mod_cast (show (t:ℤ)=firstT+v*(k.toNat:ℤ) by rwa [Int.toNat_of_nonneg kp])
  · exact_mod_cast (show (u:ℤ)=firstU+p*(k.toNat:ℤ) by rwa [Int.toNat_of_nonneg kp])

private theorem drop_at (n : ℕ) : ∀ h x : ℕ,
    0<shortcutStep^[h] x → shortcutStep^[h] x<n → drops n h x=true
  | 0,x,p,s => by
    change decide (0<x ∧ x<n)=true
    exact decide_eq_true ⟨p,s⟩
  | h+1,x,p,s => by
    change (_ || drops n h (shortcutStep x))=true
    apply Bool.or_eq_true_iff.mpr
    right
    apply drop_at n h _
    · simpa only [Function.iterate_succ_apply] using p
    · simpa only [Function.iterate_succ_apply] using s

theorem whole_drop (h a ds x s : ℕ)
    (head : (shortcutStep^[h] a,shortcutSlope h a)=(x,s))
    (pos : 0<x) (less : x<a) (gain : s≤2^h) (time : h≤a.size) (k : ℕ) :
    ¬Live (a+2^h*(ds*k)) := by
  have orbit := (shortcutIterate_add_pow h a (ds*k)).trans
    (congrArg (fun q : ℕ × ℕ => q.1+q.2*(ds*k)) head)
  have min := Nat.lt_of_lt_of_le pos (Nat.le_add_right x (s*(ds*k)))
  have lt := Nat.add_lt_add_of_lt_of_le less (Nat.mul_le_mul_right (ds*k) gain)
  have ok := drop_at (a+2^h*(ds*k)) h _ (orbit.symm ▸ min) (orbit.symm ▸ lt)
  have age := time.trans (Nat.size_le_size (Nat.le_add_right a (2^h*(ds*k))))
  exact fun live => Bool.noConfusion ((drops_mono _ _ _ _ age ok).symm.trans live)

end CollatzConjecture.OneFamilySourceIncidenceTools
