import Collatz.Community.Ledger.OriginalPostCrestWalletRollback

/-! # The terminal comparison uses only a finite binary residue

After a long odd run both candidate crests are three-powers times
one cofactor minus one. Once the two odd counts are fixed, the affine
slopes of their final words coincide. Equality then depends only on
the positive representative of that cofactor modulo the word length's
power of two.
-/
namespace CollatzConjecture.OriginalPostCrestBinaryPhase

open Function
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 125000

def representative (r z : ℕ) := 1+(z-1)%2^r
def top (a z : ℕ) := 3^a*z-1

theorem representative_spec {z : ℕ} (r : ℕ) (pos : 0<z) :
    0<representative r z ∧ representative r z≤2^r ∧
    z=representative r z+2^r*((z-1)/2^r) := by
  have rem:=Nat.mod_lt (z-1) (show 0<(2:ℕ)^r by positivity)
  have line:=Nat.mod_add_div (z-1) (2^r)
  dsimp only [representative];omega

private theorem decompose (a r i b : ℕ) (bp : 0<b) : top a (b+2^r*i)=top a b+2^r*(3^a*i) := by
  unfold top
  have positive : 0<3^a*b := by positivity
  rw [Nat.mul_add,show 3^a*(2^r*i)=2^r*(3^a*i) by ring]
  omega

theorem count {z : ℕ} (a r : ℕ) (zp : 0<z) :
    shortcutOddCount r (top a z)=shortcutOddCount r (top a (representative r z)) := by
  obtain ⟨bp,_,line⟩:=representative_spec r zp
  calc
    _ = shortcutOddCount r (top a (representative r z+2^r*((z-1)/2^r))) :=
      congrArg (fun v=>shortcutOddCount r (top a v)) line
    _ = _ := by rw [decompose _ _ _ _ bp,shortcutOddCount_add_pow]

def Compatible (r b p q : ℕ) : Prop :=
  shortcutOddCount r (top r b)=p ∧ shortcutOddCount r (top (r+p-q) b)=q ∧
    T^[r] (top (r+p-q) b)=T^[r] (top r b)

/-- The same finite test works for every height producing this cofactor. -/
theorem compatible_iff {r p q z : ℕ} (zp : 0<z) (phase : q≤r) :
    Compatible r z p q ↔ Compatible r (representative r z) p q := by
  let b:=representative r z
  let i:=(z-1)/2^r
  obtain ⟨bp,_,line⟩:=representative_spec r zp
  have result (a : ℕ) : T^[r] (top a z)=T^[r] (top a b)+3^(shortcutOddCount r (top a b)+a)*i := by
    calc
      _ = T^[r] (top a (b+2^r*i)) := congrArg (fun v=>T^[r] (top a v)) line
      _ = _ := by rw [decompose _ _ _ _ bp,shortcutIterate_add_pow,shortcutSlope_eq_three_pow,pow_add,Nat.mul_assoc]
  unfold Compatible
  rw [count r r zp,count (r+p-q) r zp]
  refine and_congr_right fun one=>and_congr_right fun two=>?_
  change shortcutOddCount r (top r b)=p at one
  change shortcutOddCount r (top (r+p-q) b)=q at two
  rw [result (r+p-q),result r,one,two,show q+(r+p-q)=p+r by omega]
  exact Nat.add_right_cancel_iff

#print axioms compatible_iff
end CollatzConjecture.OriginalPostCrestBinaryPhase
