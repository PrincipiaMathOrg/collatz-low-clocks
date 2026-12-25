import Collatz.Community.Ledger.OriginalPostTowerWordPairs

/-! # A thirty-one-grade ordinary crest meeting

The common binary address gives three odd letters on the larger crest and
34 on the smaller one. Their 71-step affine coefficients therefore agree
on every translate. The large crest lies in the seven-modulo-sixteen phase.
-/
namespace CollatzConjecture.OriginalThirtyOneCrestGap

open Function
local notation "T" => shortcutStep
set_option Elab.async false

abbrev residue : ℕ := 684522786123017704661
abbrev clock : ℕ := 71

theorem compatible : (3^31*residue)%16=7 := by decide +kernel

/-- The address is read directly off the large crest, where the rational
cofactor is −1/9 up to the deliberate flip of its final binary digit. -/
theorem upper_address : (9*(3^31*residue)+1)%2^clock=2^(clock-1) := by decide +kernel

private theorem sub_one_add {a : ℕ} (positive : 0<a) (b : ℕ) : a+b-1=(a-1)+b := by omega

private theorem cylinder (t : ℕ) :
    T^[clock] (3^31*(residue+2^clock*t)-1)=T^[clock] (residue+2^clock*t-1) := by
  have large : 3^31*(residue+2^clock*t)-1=(3^31*residue-1)+2^clock*(3^31*t) := by
    rw [Nat.mul_add,show 3^31*(2^clock*t)=2^clock*(3^31*t) by ring]
    exact sub_one_add (by decide +kernel) _
  have small : residue+2^clock*t-1=(residue-1)+2^clock*t := sub_one_add (by decide +kernel) _
  rw [large,small,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show T^[clock] (3^31*residue-1)=4834826319874457 by decide +kernel,
    show T^[clock] (residue-1)=4834826319874457 by decide +kernel,
    show shortcutSlope clock (3^31*residue-1)=3^3 by decide +kernel,
    show shortcutSlope clock (residue-1)=3^34 by decide +kernel]
  ring

theorem meet {n : ℕ} (phase : n ≡ residue [MOD 2^clock]) :
    T^[clock] (3^31*n-1)=T^[clock] (n-1) := by
  have rem : n%2^clock=residue := phase
  have form : n=residue+2^clock*(n/2^clock) :=
    (Nat.mod_add_div n (2^clock)).symm.trans (congrArg (fun a=>a+2^clock*(n/2^clock)) rem)
  exact form ▸ cylinder (n/2^clock)

#print axioms meet
end CollatzConjecture.OriginalThirtyOneCrestGap
