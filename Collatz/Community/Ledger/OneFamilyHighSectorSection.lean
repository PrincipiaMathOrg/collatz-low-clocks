import Collatz.Community.Ledger.OneFamilyPhaseThreeUniqueReturn

namespace CollatzConjecture.OneFamilyHighSectorSection
open TriplingOneFamilySparseRequests
open TriplingMersenneSupport (S paperRequests)
open OneFamilyChainEndToEnd (V S_mod_nine)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyPhaseThreeUniqueReturn (exceptions SmallWallet)

/-- Both axes distinguish the twenty authentic rows. -/
private def apart (r z : RequestRay) : Prop :=
  r=z ∨ r.parentBase % Nat.gcd r.parentStride z.parentStride ≠
        z.parentBase % Nat.gcd r.parentStride z.parentStride
private instance (r z : RequestRay) : Decidable (apart r z) := by unfold apart; infer_instance

theorem buyer_unique {r z : RequestRay} (hr : r∈exceptions) (hz : z∈exceptions)
    {t u : ℕ} (eq : parent r t=parent z u) : r=z := by
  have table : exceptions.all (fun a => exceptions.all (fun b => decide (apart a b)))=true := by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table r hr) z hz) with same|miss
  · exact same
  · exfalso
    apply miss
    have dl := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left r.parentStride z.parentStride)
    have dr := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right r.parentStride z.parentStride)
    have h := congrArg (fun x => x % Nat.gcd r.parentStride z.parentStride) eq
    simpa only [parent,Nat.add_mod,Nat.mul_mod,dl,dr,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] using h

def Pair (P : ℕ → Prop) (M b : ℕ) : Prop :=
  0<b ∧ S b ∧ TriplingAgreementBelowWith V P b ∧ ¬Q P b ∧ 134217728*M < 2187*b

def Section (P : ℕ → Prop) (M : ℕ) : Prop :=
  SmallWallet P M ∧ ∃ r∈exceptions, ∃ t, r∈paperRequests ∧ source r t=M ∧
    let D := parent r t
    0<D ∧ S D ∧ Residual4 D ∧ D<196609*M ∧ ¬Q P D

/-- At fixed P the original first buyer is recovered within the finite prefix
ending at any of the returned separating buyers. -/
theorem recover {P : ℕ → Prop} {M D : ℕ}
    (prior : ∀ x, 0<x → x<M → (P x ↔ P 1)) (wallet : SmallWallet P M)
    (pos : 0<D) (live : S D) (cap : D<196609*M) (fail : ¬Q P D) :
    ∃ b≤D, Pair P M b ∧ ∀ c, 0<c → S c → ¬Q P c → b≤c := by
  classical
  let F (x : ℕ) := 0<x ∧ S x ∧ ¬Q P x
  have ex : ∃ x, F x := ⟨D,pos,live,fail⟩
  let b := Nat.find ex
  obtain ⟨pb,sb,fb⟩ := Nat.find_spec ex
  have least (c : ℕ) (pc : 0<c) (sc : S c) (fc : ¬Q P c) : b≤c :=
    Nat.find_min' ex (show F c from ⟨pc,sc,fc⟩)
  have bd := least D pos live fail
  have original : TriplingAgreementBelowWith V P b := by
    intro c pc _ cheaper
    rw [show V b=b from rank_at_sparse sb] at cheaper
    by_cases sc : S c
    · rw [show V c=c from rank_at_sparse sc] at cheaper
      by_contra fc
      have := least c pc sc fc
      omega
    · have off : V c=9*196609*c := by unfold V rank; exact ite_eq_right sc
      rw [off] at cheaper
      exact (prior c pc (by omega)).trans (prior (9*c-1) (by omega) (by omega)).symm
  have high : 134217728*M < 2187*b := by
    by_contra! cheap
    exact fb (wallet b pb sb cheap)
  exact ⟨b,bd,⟨pb,sb,original,fb,high⟩,least⟩

/-- Exact fixed-invariant section for the indicated half-plane. -/
theorem section_iff {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {M : ℕ}
    (pm : 0<M) (bad : ¬(P M ↔ P 1)) (prior : ∀ x, 0<x → x<M → (P x ↔ P 1)) :
    (∃ b, Pair P M b) ↔ Section P M := by
  constructor
  · rintro ⟨b,_,_,below,_,large⟩
    obtain ⟨r,mem,t,real,hm,_,_,live,res,_,fail⟩ :=
      OneFamilyPhaseThreeUniqueReturn.sector b M inv below pm bad prior large
    obtain ⟨_,bounds⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r real
    obtain ⟨pos,_,cap⟩ := bounds t
    rw [hm] at cap
    exact ⟨OneFamilyPhaseThreeUniqueReturn.sector_wallet below large,r,mem,t,real,hm,pos,live,res,cap,fail⟩
  · rintro ⟨wallet,r,_,t,_,_,pos,live,_,cap,fail⟩
    obtain ⟨b,_,pair,_⟩ := recover prior wallet pos live cap fail
    exact ⟨b,pair⟩

/-- Coefficient of degree d and charge x in the sum of the standard unary
theta components for this row, after clearing their common degree denominator. -/
def thetaCoeff (r : RequestRay) (d x : ℕ) : Nat :=
  if d=x*x ∧ x%r.sourceStride=r.sourceBase%r.sourceStride then 1 else 0

theorem coefficient_chart (r : RequestRay) (M : ℕ) :
    (r.sourceBase≤M ∧ thetaCoeff r (M*M) M=1) ↔ ∃ t, source r t=M := by
  have coeff : thetaCoeff r (M*M) M=1 ↔ M%r.sourceStride=r.sourceBase%r.sourceStride := by
    by_cases h : M%r.sourceStride=r.sourceBase%r.sourceStride <;> simp [thetaCoeff,h]
  rw [coeff]
  constructor
  · rintro ⟨onset,rem⟩
    let s := r.sourceStride
    let a := r.sourceBase
    have hq : a/s≤M/s := Nat.div_le_div_right onset
    let t := M/s-a/s
    have sum : t+a/s=M/s := by dsimp [t]; omega
    have mul := congrArg (fun j=>s*j) sum
    rw [Nat.mul_add] at mul
    have hM := Nat.mod_add_div M s
    have ha := Nat.mod_add_div a s
    change M%s=a%s at rem
    refine ⟨t,?_⟩
    change a+s*t=M
    omega
  · rintro ⟨t,rfl⟩
    constructor
    · unfold source; omega
    · simp [source,Nat.add_mod]

/-- The coefficient and natural onset select exactly one representative on
every genuine pair in the sector. -/
theorem unique_selection {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {M b : ℕ}
    (pm : 0<M) (bad : ¬(P M ↔ P 1)) (prior : ∀ x, 0<x → x<M → (P x ↔ P 1))
    (pair : Pair P M b) :
    ∃! r, r∈exceptions ∧ r.sourceBase≤M ∧ thetaCoeff r (M*M) M=1 := by
  obtain ⟨_,r,mem,t,_,atM,_⟩ := (section_iff inv pm bad prior).mp ⟨b,pair⟩
  refine ⟨r,⟨mem,(coefficient_chart r M).mpr ⟨t,atM⟩⟩,?_⟩
  rintro z ⟨hz,onset,read⟩
  obtain ⟨u,hit⟩ := (coefficient_chart z M).mp ⟨onset,read⟩
  exact OneFamilyPhaseThreeUniqueReturn.unique_row hz mem (hit.trans atM.symm)

#print axioms coefficient_chart
#print axioms unique_selection

#print axioms buyer_unique
#print axioms recover
#print axioms section_iff
end CollatzConjecture.OneFamilyHighSectorSection
