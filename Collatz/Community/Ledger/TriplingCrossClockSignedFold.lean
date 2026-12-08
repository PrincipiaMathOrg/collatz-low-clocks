import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingUpperHalvingReturn
import Collatz.Ledger.GapTwoDyadicAdaptive

/-!
# A single affine signed-fold certificate for several upper clocks
The seed and slope check lift an ordinary shortcut identity to every point
of the physical progression. Exact cofactor oddness is used only to identify
the label of 3v+1 with that of v. The funded conclusion keeps the original
parent and its induction hypothesis.
-/
namespace CollatzConjecture.TriplingCrossClockSignedFold
open Function

/-- Two seed coordinates describe the entire binary progression at clock g. -/
structure Certificate where
  seed : ℕ
  cofactor : ℕ

def Certificate.Valid (r : Certificate) (g p : ℕ) : Prop :=
  0<r.seed ∧ r.seed<2^g ∧ 3^p*r.seed=1+2^g*r.cofactor ∧
  shortcutStep^[g] (r.seed-1)=3*r.cofactor+1 ∧
  shortcutSlope g (r.seed-1)=3^(p+1)

instance (r : Certificate) (g p : ℕ) : Decidable (r.Valid g p) := by
  unfold Certificate.Valid
  infer_instance

private theorem labels {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {x y t : ℕ} (h : shortcutStep^[t] x=y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The affine lift does not require the physical cofactor to be odd. -/
theorem ordinaryFold {r : Certificate} {g p A v : ℕ} (cert : r.Valid g p)
    (physical : 3^p*A=1+2^g*v) : shortcutStep^[g] (A-1)=3*v+1 := by
  obtain ⟨pos,small,eqn,orbit,slope⟩ := cert
  have hm : 3^p*A ≡ 3^p*r.seed [MOD 2^g] := by
    rw [physical,eqn]
    change (1+2^g*v)%(2^g)=(1+2^g*r.cofactor)%(2^g)
    simp
  have cop : Nat.Coprime (2^g) (3^p) := ((by decide : Nat.Coprime 2 3).pow_left g).pow_right p
  have am := Nat.ModEq.cancel_left_of_coprime cop hm
  change A%(2^g)=r.seed%(2^g) at am
  rw [Nat.mod_eq_of_lt small] at am
  let j := A/(2^g)
  have acoord : A=r.seed+2^g*j := by dsimp [j];rw [←am, Nat.mod_add_div]
  have vcoord : v=r.cofactor+3^p*j := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<2^g by positivity)
    have eq' : 1+2^g*v=1+2^g*(r.cofactor+3^p*j) := by
      calc
        1+2^g*v = 3^p*A := physical.symm
        _ = 3^p*r.seed + 3^p*(2^g*j) := by rw [acoord,Nat.mul_add]
        _ = 1+2^g*(r.cofactor+3^p*j) := by rw [eqn];ring
    exact Nat.add_left_cancel eq'
  have ycoord : A-1=(r.seed-1)+2^g*j := by clear * - acoord pos;omega
  rw [ycoord,shortcutIterate_add_pow,orbit,slope,vcoord,pow_succ]
  ring

/-- For an even cofactor, the next ordinary value is exactly 9w+2. -/
theorem ordinaryFoldEven {r : Certificate} {g p A w : ℕ} (cert : r.Valid g p)
    (physical : 3^p*A=1+2^g*(2*w)) : shortcutStep^[g+1] (A-1)=9*w+2 := by
  rw [iterate_succ_apply',ordinaryFold cert physical]
  rw [show 3*(2*w)+1=2*(3*w)+1 by ring]
  simp [shortcutStep]
  omega

/-- An accepted fold identifies the shortcut labels at the signed site and
the odd cofactor, including any number of preliminary odd shortcuts. -/
theorem signedSite {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {r : Certificate} {g p h u v : ℕ} (cert : r.Valid g p) (hu : 0<u) (oddv : Odd v)
    (physical : 3^(h+p)*u=1+2^g*v) : P (2^h*u-1) ↔ P v := by
  have fac : 3^p*(3^h*u)=1+2^g*v := by
    rw [←physical,pow_add];ring
  have first := labels hp (adaptive_odd_shift h u hu)
  have last := labels hp (ordinaryFold cert fac)
  have oddstep : 2*shortcutStep v=3*v+1 := by
    rw [shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr oddv)]
    have hm := Nat.odd_iff.mp oddv
    omega
  have doubled := labels hp (shortcutFork_halvings 1 (shortcutStep v))
  change P (2*shortcutStep v) ↔ P (shortcutStep v) at doubled
  rw [oddstep] at doubled
  exact first.trans (last.trans (doubled.trans (hp v).symm))

/-- A licensed fold can reuse any parent-funded proof of the signed site.
No comparison or induction hypothesis at a transformed parent is needed. -/
theorem atOriginalParent {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {r : Certificate} {b d D h p g u v : ℕ} (cert : r.Valid g p) (hg : 2≤g)
    (base : b=2^d*u) (phase : D=d+2 ∨ D=d+3) (donorPhase : D=h+p)
    (hu : 0<u) (oddv : Odd v) (physical : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith W P b)
    (lower : 38*u<W b) (paid : P (2^h*u-1) ↔ P 1) : P b ↔ P (9*b-1) := by
  have low := TriplingInitialInterval38.initial_interval hp hw below hu lower
  have source := labels hp (shortcutFork_halvings d u)
  rw [←base] at source
  have folded := signedSite hp cert hu oddv (donorPhase ▸ physical)
  have upper := triplingUpperHalving_upperLabel hp hu hg phase physical
  rw [←base] at upper
  exact source.trans (low.trans (paid.symm.trans (folded.trans upper.symm)))

/-- The strict factor-38 bound closes both arms for the original compatible rank. -/
theorem fundedFold {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {r : Certificate} {b d D h p g u v : ℕ} (cert : r.Valid g p) (hg : 2≤g)
    (base : b=2^d*u) (phase : D=d+2 ∨ D=d+3) (donorPhase : D=h+p)
    (hu : 0<u) (oddv : Odd v) (physical : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith W P b) (lower : 38*u<W b)
    (positive : 0<2^h*u-1) (upper : 38*(2^h*u-1)<W b) : P b ↔ P (9*b-1) :=
  atOriginalParent hp hw cert hg base phase donorPhase hu oddv physical below lower
    (TriplingInitialInterval38.initial_interval hp hw below positive upper)

theorem clock7 : (⟨19, 4⟩ : Certificate).Valid 7 3 := by decide +kernel
theorem clock13 : (⟨6203, 184⟩ : Certificate).Valid 13 5 := by decide +kernel
theorem clock17 : (⟨7971, 133⟩ : Certificate).Valid 17 7 := by decide +kernel
theorem clock21 : (⟨481483, 4519⟩ : Certificate).Valid 21 9 := by decide +kernel
theorem clock28 : (⟨239107163, 1420133⟩ : Certificate).Valid 28 13 := by decide +kernel
theorem clock31 : (⟨272916275, 22513⟩ : Certificate).Valid 31 11 := by decide +kernel
theorem clock49 : (⟨365244144656739, 61080464821⟩ : Certificate).Valid 49 23 := by decide +kernel

#print axioms ordinaryFold
#print axioms ordinaryFoldEven
#print axioms signedSite
#print axioms atOriginalParent
#print axioms fundedFold
#print axioms clock49
end CollatzConjecture.TriplingCrossClockSignedFold
