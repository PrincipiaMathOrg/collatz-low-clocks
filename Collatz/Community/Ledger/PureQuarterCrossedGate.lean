import Collatz.Community.Ledger.PureSmallCofactorHelper
import Collatz.Community.Ledger.PureTernaryPhaseLift

namespace CollatzConjecture.PureQuarterCrossedGate
open Function TriplingNineStackedThree
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def B (n : ℕ) := 6067853548861946199015412+88230205055486500383227904*n
def C (n : ℕ) := 1496545619093056448782363+21760664753063325144711168*n

private theorem affine (h a d r s : ℕ)
    (base : shortcutStep^[h] a = r) (slope : 3^shortcutOddCount h a*d = s)
    (n : ℕ) : shortcutStep^[h] (a+2^h*(d*n)) = r+s*n := by
  rw [shortcutIterate_add_two_pow_mul, base, ← mul_assoc, slope]

/-- Strict-quarter p=12 crossed gate from the published n-dd4415c192 witness. -/
theorem contacts (n : ℕ) :
    shortcutStep^[23] (C n) = shortcutStep^[6] (B n) ∧
    shortcutStep^[26] (9*C n-1) = shortcutStep^[9] (9*B n-1) := by
  have cl := affine 23 1496545619093056448782363 2594073385365405696
    853291905308711184236543 12407372585927789116391424
    (by decide +kernel) (by decide +kernel) n
  have bl := affine 6 6067853548861946199015412 1378596953991976568487936
    853291905308711184236543 12407372585927789116391424
    (by decide +kernel) (by decide +kernel) n
  have cu := affine 26 13468910571837508039041266 2918332558536081408
    8639580541250700740394991 125624647432518864803463168
    (by decide +kernel) (by decide +kernel) n
  have bu := affine 9 54610681939757515791138707 1550921573240973639548928
    8639580541250700740394991 125624647432518864803463168
    (by decide +kernel) (by decide +kernel) n
  have ecl : C n=1496545619093056448782363+2^23*(2594073385365405696*n) := by
    unfold C; omega
  have ebl : B n=6067853548861946199015412+2^6*(1378596953991976568487936*n) := by
    unfold B; omega
  have ecu : 9*C n-1=13468910571837508039041266+2^26*(2918332558536081408*n) := by
    unfold C; omega
  have ebu : 9*B n-1=54610681939757515791138707+2^9*(1550921573240973639548928*n) := by
    unfold B; omega
  exact ⟨by rw [ecl,ebl,cl,bl],by rw [ecu,ebu,cu,bu]⟩

theorem smaller (n : ℕ) : 0<C n ∧ C n<B n ∧ C n%9=1 := by
  unfold B C; omega

theorem quarter (n : ℕ) : 4*C n<B n := by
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
    (2:ℕ)^(812+66*108831) ≡ 4351297 [MOD 3^(12+2)] := by
  let bits := [true,true,false,true,true,false,true,true,false,false,true,true,true,false,true,false,false,true,false,true,false,true,false]
  have h := fold_mod (3^(12+2)) bits 0 1 (by simp [Nat.ModEq])
  have he : bits.foldl expStep 0=812+66*108831 := by decide +kernel
  have hr : bits.foldl (resStep (3^(12+2))) 1=4351297 := by decide +kernel
  rw [he,hr] at h
  exact h

theorem physical (v : ℕ) :
    let A := (2:ℕ)^(812+66*(108831+531441*v))
    ∃ n, A-12=B n ∧ (131072*A-1879445)/531441=C n := by
  dsimp only
  let w := (2:ℕ)^(748+66*(108831+531441*v))
  have hw : (2:ℕ)^(812+66*(108831+531441*v))=2^64*w := by
    unfold w
    rw [←pow_add]
    congr 1
    omega
  have h := PureTernaryPhaseLift.phase_progression 12 4351297 108831 base_phase v
  change (2:ℕ)^(812+66*(108831+531441*v)) ≡ 4351297 [MOD 4782969] at h
  rw [hw] at h
  have hm : w ≡ 328939 [MOD 4782969] := calc
    _ ≡ (270121*2^64)*w [MOD 4782969] := by
      simpa only [one_mul] using ((by decide +kernel : 270121*(2:ℕ)^64 ≡ 1 [MOD 4782969]).mul_right w).symm
    _ = 270121*(2^64*w) := by ring
    _ ≡ 270121*4351297 [MOD 4782969] := h.mul_left 270121
    _ ≡ 328939 [MOD 4782969] := by decide +kernel
  change w%4782969=328939 at hm
  have e := Nat.mod_add_div w 4782969
  rw [hm] at e
  refine ⟨w/4782969,?_,?_⟩
  · unfold B; rw [hw]; omega
  · unfold C; rw [hw]; omega

/-- Actual strict-quarter payment on this full grade progression; not all grades. -/
theorem pure_payment {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P
      (2^(812+66*(108831+531441*v))-12)) :
    P (2^(812+66*(108831+531441*v))-12) ↔
      P (9*(2^(812+66*(108831+531441*v))-12)-1) := by
  obtain ⟨n,hn,_⟩ := physical v
  rw [hn] at below ⊢
  exact pay inv n below

/-- A strict quarter helper with both actual contacts and the full fee, on the
specified pure progression. -/
theorem pure_quarter_helper (v : ℕ) :
    let Bv := (2:ℕ)^(812+66*(108831+531441*v))-12
    ∃ C : ℕ, 0<C ∧ 4*C<Bv ∧ C%9=1 ∧
      EvenCoverActualParent.W C=81000*C ∧
      EvenCoverActualParent.W Bv=81000*Bv ∧
      shortcutStep^[23] C=shortcutStep^[6] Bv ∧
      shortcutStep^[26] (9*C-1)=shortcutStep^[9] (9*Bv-1) := by
  dsimp only
  obtain ⟨n,hn,_⟩ := physical v
  rw [hn]
  exact ⟨C n,(smaller n).1,quarter n,(smaller n).2.2,(exact_fee n).2,
    (exact_fee n).1,(contacts n).1,(contacts n).2⟩

#print axioms contacts
#print axioms smaller
#print axioms quarter
#print axioms pure_quarter_helper
#print axioms exact_fee
#print axioms pay
#print axioms physical
#print axioms pure_payment
end CollatzConjecture.PureQuarterCrossedGate
