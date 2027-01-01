import Collatz.Community.Ledger.PureSmallCofactorHelper
import Collatz.Community.Ledger.PureTernaryPhaseLift

namespace CollatzConjecture.PureLaterCrossedGate
open Function TriplingNineStackedThree
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def B (n : ℕ) := 697863977034334833278451700+794071845499378503449051136*n
def C (n : ℕ) := 611974208975851344334270843+696341272098026404630757376*n

private theorem affine (h a d r s : ℕ)
    (base : shortcutStep^[h] a = r) (slope : 3^shortcutOddCount h a*d = s)
    (n : ℕ) : shortcutStep^[h] (a+2^h*(d*n)) = r+s*n := by
  rw [shortcutIterate_add_two_pow_mul, base, ← mul_assoc, slope]

/-- The new p=14, m=1 crossed gate uses different raw clocks;
both ends are actual positive shortcut contacts. -/
theorem contacts (n : ℕ) :
    shortcutStep^[28] (C n) = shortcutStep^[6] (B n) ∧
    shortcutStep^[42] (9*C n-1) = shortcutStep^[20] (9*B n-1) := by
  have cl := affine 28 611974208975851344334270843 2594073385365405696
    98137121770453335929782271 111666353273350102047522816
    (by decide +kernel) (by decide +kernel) n
  have bl := affine 6 697863977034334833278451700 12407372585927789116391424
    98137121770453335929782271 111666353273350102047522816
    (by decide +kernel) (by decide +kernel) n
  have cu := affine 42 5507767880782662099008437586 1424967069597696
    1061077680070220770260811759 1207358366901498445276643328
    (by decide +kernel) (by decide +kernel) n
  have bu := affine 20 6280775793309013499506065299 6815573319906622439424
    1061077680070220770260811759 1207358366901498445276643328
    (by decide +kernel) (by decide +kernel) n
  have ecl : C n=611974208975851344334270843+2^28*(2594073385365405696*n) := by
    unfold C; omega
  have ebl : B n=697863977034334833278451700+2^6*(12407372585927789116391424*n) := by
    unfold B; omega
  have ecu : 9*C n-1=5507767880782662099008437586+2^42*(1424967069597696*n) := by
    unfold C; omega
  have ebu : 9*B n-1=6280775793309013499506065299+2^20*(6815573319906622439424*n) := by
    unfold B; omega
  exact ⟨by rw [ecl,ebl,cl,bl],by rw [ecu,ebu,cu,bu]⟩

theorem smaller (n : ℕ) : 0<C n ∧ C n<B n ∧ C n%9=1 := by
  unfold B C; omega

private theorem normalB (n : ℕ) : MersenneFiveWords.normal (B n) := by
  unfold MersenneFiveWords.normal B
  left; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  omega

private theorem normalC (n : ℕ) : MersenneFiveWords.normal (C n) := by
  unfold MersenneFiveWords.normal C
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  omega

theorem exact_fee (n : ℕ) :
    EvenCoverActualParent.W (B n)=81000*B n ∧
    EvenCoverActualParent.W (C n)=81000*C n :=
  ⟨MersenneAdjacentPrice.exact_fee (normalB n),MersenneAdjacentPrice.exact_fee (normalC n)⟩

private theorem sameLabel {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {h j a b : ℕ} (meet : shortcutStep^[h] a = shortcutStep^[j] b) : P a ↔ P b := by
  have path (r x : ℕ) : P x ↔ P (shortcutStep^[r] x) := by
    induction r with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
  have p := path h a
  rw [meet] at p
  exact p.trans (path j b).symm

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (B n)) :
    P (B n) ↔ P (9*B n-1) := by
  obtain ⟨lo,hi⟩ := contacts n
  obtain ⟨pos,small,unit⟩ := smaller n
  have cash : EvenCoverActualParent.W (C n)<EvenCoverActualParent.W (B n) := by
    rw [(exact_fee n).1,(exact_fee n).2]
    exact Nat.mul_lt_mul_of_pos_left small (by decide)
  exact (sameLabel inv lo).symm.trans
    ((below _ pos unit cash).trans (sameLabel inv hi))

private def expStep (e : ℕ) (a : Bool) : ℕ := e+e+(if a then 1 else 0)
private def resStep (m z : ℕ) (a : Bool) : ℕ := (z*z*(if a then 2 else 1))%m
private theorem fold_mod (m : ℕ) (bits : List Bool) (e z : ℕ)
    (hz : (2:ℕ)^e ≡ z [MOD m]) :
    (2:ℕ)^(bits.foldl expStep e) ≡ bits.foldl (resStep m) z [MOD m] := by
  induction bits generalizing e z with
  | nil => exact hz
  | cons a bits ih =>
    simp only [List.foldl_cons]
    apply ih
    cases a
    · change (2:ℕ)^(e+e+0) ≡ (z*z*1)%m [MOD m]
      rw [Nat.add_zero,pow_add,Nat.mul_one]
      exact (hz.mul hz).trans (by simp [Nat.ModEq])
    · change (2:ℕ)^(e+e+1) ≡ (z*z*2)%m [MOD m]
      rw [pow_succ,pow_add]
      exact ((hz.mul hz).mul_right 2).trans (by simp [Nat.ModEq])

private theorem base_phase :
    (2:ℕ)^(812+66*3116983) ≡ 21649918 [MOD 3^(14+2)] := by
  let bits := [true,true,false,false,false,true,false,false,false,false,true,true,false,false,false,true,false,false,false,false,false,true,false,true,true,false,true,false]
  have h := fold_mod (3^(14+2)) bits 0 1 (by simp [Nat.ModEq])
  have he : bits.foldl expStep 0=812+66*3116983 := by decide +kernel
  have hr : bits.foldl (resStep (3^(14+2))) 1=21649918 := by decide +kernel
  rw [he,hr] at h
  exact h

theorem physical (v : ℕ) :
    let A := (2:ℕ)^(812+66*(3116983+4782969*v))
    ∃ n, A-12=B n ∧ (4194304*A-49775581)/4782969=C n := by
  dsimp only
  let w := (2:ℕ)^(748+66*(3116983+4782969*v))
  have hw : (2:ℕ)^(812+66*(3116983+4782969*v))=2^64*w := by
    unfold w
    rw [←pow_add]
    congr 1
    omega
  have h := PureTernaryPhaseLift.phase_progression 14 21649918 3116983 base_phase v
  change (2:ℕ)^(812+66*(3116983+4782969*v)) ≡ 21649918 [MOD 43046721] at h
  rw [hw] at h
  have hm : w ≡ 37831282 [MOD 43046721] := calc
    _ ≡ (24184966*2^64)*w [MOD 43046721] := by
      simpa only [one_mul] using ((by decide +kernel : 24184966*(2:ℕ)^64 ≡ 1 [MOD 43046721]).mul_right w).symm
    _ = 24184966*(2^64*w) := by ring
    _ ≡ 24184966*21649918 [MOD 43046721] := h.mul_left 24184966
    _ ≡ 37831282 [MOD 43046721] := by decide +kernel
  change w%43046721=37831282 at hm
  have e := Nat.mod_add_div w 43046721
  rw [hm] at e
  refine ⟨w/43046721,?_,?_⟩
  · unfold B; rw [hw]; omega
  · unfold C; rw [hw]; omega

/-- One of the five new checked-paper nonliteral paid progressions,
not a claim of all-grade or quarter shrink. -/
theorem pure_payment {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P
      (2^(812+66*(3116983+4782969*v))-12)) :
    P (2^(812+66*(3116983+4782969*v))-12) ↔
      P (9*(2^(812+66*(3116983+4782969*v))-12)-1) := by
  obtain ⟨n,hn,_⟩ := physical v
  rw [hn] at below ⊢
  exact pay inv n below

#print axioms contacts
#print axioms smaller
#print axioms exact_fee
#print axioms pay
#print axioms physical
#print axioms pure_payment
end CollatzConjecture.PureLaterCrossedGate
