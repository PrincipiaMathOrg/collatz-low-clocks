import Collatz.Community.Ledger.OneFamilyHighSectorSection

namespace CollatzConjecture.OneFamilyOuterPriceSection

open TriplingOneFamilySparseRequests
open TriplingMersenneSupport (S paperRequests)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyPhaseThreeUniqueReturn (exceptions SmallWallet)
open OneFamilyHighSectorSection (Pair)
open OneFamilyChainEndToEnd (V)

def r18717 : RequestRay := ⟨113994523,107495424,22412235390346,21134460321792⟩
def r18808 : RequestRay := ⟨1661904667,1289945088,326743752981898,253613523861504⟩
def expensive (r : RequestRay) : Prop := r=r18717 ∨ r=r18808
private instance (r : RequestRay) : Decidable (expensive r) := by unfold expensive; infer_instance

theorem two_rows {r : RequestRay} (mem : r∈exceptions) (t : ℕ)
    (large : 196608*source r t<parent r t) : expensive r := by
  have book : exceptions.all (fun q => decide (expensive q ∨
    (q.parentBase≤196608*q.sourceBase ∧ q.parentStride≤196608*q.sourceStride)))=true := by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp book r mem) with hit|⟨base,stride⟩
  · exact hit
  · have all := Nat.add_le_add base (Nat.mul_le_mul_right t stride)
    have cap : parent r t≤196608*source r t := by
      simpa only [parent,source,Nat.mul_add,Nat.mul_assoc] using all
    omega

theorem price {r : RequestRay} (hit : expensive r) (t : ℕ) :
    parent r t=196608*source r t+212362 := by
  rcases hit with h|h <;> subst r <;> simp [source,parent,r18717,r18808,Nat.mul_add] <;> omega

def Allowance (P : ℕ → Prop) (M : ℕ) :=
  ∀ c, 0<c → S c → c≤196608*M → Q P c

def Outer (P : ℕ → Prop) (M b : ℕ) := Pair P M b ∧ 196608*M<b

def Section (P : ℕ → Prop) (M : ℕ) : Prop :=
  Allowance P M ∧ ∃ r, expensive r ∧ r∈paperRequests ∧ ∃ t, source r t=M ∧
    let D := parent r t
    0<D ∧ S D ∧ Residual4 D ∧ D<196609*M ∧ ¬Q P D

/-- At the original first separator every genuine comparison through the
lower boundary is affordable. -/
theorem allowance {P : ℕ → Prop} {M b : ℕ} (occurs : Outer P M b) : Allowance P M := by
  obtain ⟨⟨_,sb,below,_,_⟩,high⟩ := occurs
  intro c pc sc cheap
  have admiss := sparse_profile (fuel:=Nat.size) (rays:=paperRequests) sc
  apply below c pc (by omega)
  rw [show V c=c from rank_at_sparse sc,show V b=b from rank_at_sparse sb]
  omega

theorem outer_iff {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {M : ℕ}
    (pm : 0<M) (bad : ¬(P M ↔ P 1)) (prior : ∀ x, 0<x → x<M → (P x ↔ P 1)) :
    (∃ b, Outer P M b) ↔ Section P M := by
  constructor
  · rintro ⟨b,occurs⟩
    have budget := allowance occurs
    obtain ⟨pair,hi⟩ := occurs
    obtain ⟨_,_,below,_,large⟩ := pair
    obtain ⟨r,mem,t,real,hm,le,_,live,res,_,fail⟩ :=
      OneFamilyPhaseThreeUniqueReturn.sector b M inv below pm bad prior large
    obtain ⟨_,bounds⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r real
    obtain ⟨pos,_,cap⟩ := bounds t
    rw [hm] at cap
    exact ⟨budget,r,two_rows mem t (by rw [hm]; omega),real,t,hm,pos,live,res,cap,fail⟩
  · rintro ⟨wallet,r,_,_,t,_,pD,live,_,cap,fail⟩
    have small : SmallWallet P M := by
      intro c pc sc affordable
      exact wallet c pc sc (by omega)
    obtain ⟨b,bd,pair,_⟩ := OneFamilyHighSectorSection.recover prior small pD live cap fail
    refine ⟨b,pair,?_⟩
    obtain ⟨pb,sb,_,fb,_⟩ := pair
    by_contra! h
    exact fb (wallet b pb sb h)

/-- A dimension-free bound on the finite transverse coordinate, with its
original natural orientation and the numerical residual price. -/
theorem offsets {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {M b : ℕ}
    (pm : 0<M) (bad : ¬(P M ↔ P 1)) (prior : ∀ x, 0<x → x<M → (P x ↔ P 1))
    (occurs : Outer P M b) :
    ∃ r, expensive r ∧ r∈paperRequests ∧ ∃ t, source r t=M ∧
      S (parent r t) ∧ ¬Q P (parent r t) ∧
      ∃ j≤1474, b+144*j=parent r t ∧ b+144*j=196608*M+212362 := by
  obtain ⟨⟨_,sb,below,_,large⟩,hi⟩ := occurs
  obtain ⟨r,mem,t,real,hm,le,_,live,_,_,fail⟩ :=
    OneFamilyPhaseThreeUniqueReturn.sector b M inv below pm bad prior large
  have er := two_rows mem t (by rw [hm]; omega)
  have D := price er t
  rw [hm] at D
  have shapeB := sparse_profile (fuel:=Nat.size) (rays:=paperRequests) sb
  have shapeD := sparse_profile (fuel:=Nat.size) (rays:=paperRequests) live
  refine ⟨r,er,real,t,hm,live,fail,(parent r t-b)/144,by omega,by omega,by omega⟩

def phase (b : ℕ) : ℕ := ((b-10)/144)%20736

/-- The buyer determines the odd M exactly, although its scale is unbounded. -/
theorem recover_M {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {M b : ℕ}
    (pm : 0<M) (bad : ¬(P M ↔ P 1)) (prior : ∀ x, 0<x → x<M → (P x ↔ P 1))
    (occurs : Outer P M b) : M+1=2*((b+196607)/393216) := by
  obtain ⟨r,high,_,t,hm,_,_,j,hj,_,join⟩ := offsets inv pm bad prior occurs
  obtain ⟨_,hi⟩ := occurs
  rcases high with rr|rr <;> subst r <;> simp only [source,r18717,r18808] at hm <;> omega

theorem phase_intervals {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {M b : ℕ}
    (pm : 0<M) (bad : ¬(P M ↔ P 1)) (prior : ∀ x, 0<x → x<M → (P x ↔ P 1))
    (occurs : Outer P M b) :
    (4438≤phase b ∧ phase b≤5912) ∨ (14422≤phase b ∧ phase b≤15896) := by
  obtain ⟨r,high,_,t,_,_,_,j,hj,eq,_⟩ := offsets inv pm bad prior occurs
  rcases high with rr|rr <;> subst r <;> simp only [parent,r18717,r18808] at eq
  · left
    have h : ((b-10)/144)=20736*(7505812+7077888*t)+(5912-j) := by omega
    unfold phase
    rw [h,Nat.mul_add_mod_self_left]
    simp only [Nat.mod_eq_of_lt (show 5912-j<20736 by omega)]
    omega
  · right
    have h : ((b-10)/144)=20736*(109425821+84934656*t)+(15896-j) := by omega
    unfold phase
    rw [h,Nat.mul_add_mod_self_left]
    simp only [Nat.mod_eq_of_lt (show 15896-j<20736 by omega)]
    omega

#print axioms recover_M
#print axioms phase_intervals

#print axioms two_rows
#print axioms price
#print axioms allowance
#print axioms outer_iff
#print axioms offsets
end CollatzConjecture.OneFamilyOuterPriceSection
