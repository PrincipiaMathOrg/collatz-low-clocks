import Collatz.Community.Ledger.TriplingOneFamilyCoupledQuarter

/-! Twenty physical source descents and the corresponding coupled endpoint rank. -/
namespace CollatzConjecture.TriplingOneFamilyTargetedSources
open TriplingOneFamilySourceExcision
open TriplingChargedClassRank
open TriplingLowClockTree (NCover)
open TriplingOneFamilyCoupledQuarter (endpoint endpoint_lower endpoint_labels TriplePrices coupled_price_comparison)

/-- A positive admitted parent avoiding these four classes is 10 modulo 144. -/
def marks : List (ℕ × ℕ) := [(2,1),(4,0),(8,6),(16,2)]

private theorem residue {x : ℕ} (h : Free marks x) : x%16=10 := by
  have a := h (2,1) (by decide)
  have b := h (4,0) (by decide)
  have c := h (8,6) (by decide)
  have d := h (16,2) (by decide)
  change x%2≠1 at a
  change x%4≠0 at b
  change x%8≠6 at c
  change x%16≠2 at d
  omega

/-- An accepted certificate uses only physical 214 comparisons below 34522 times its source. -/
theorem physical_descent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a s : ℕ} (t : NCover) (k : ℕ) (h : gSafe marks 34522 34522 t a s=true)
    (buy : ∀ c, 0<c → c%144=10 → c<34522*(a+s*k) → Comparison P c) : Smaller P (a+s*k) := by
  let V : ℕ → ℕ := fun c => if c%16=10 then c else 34522*(a+s*k)
  have price : Prices marks V := by
    intro x j allowed
    simp only [V,ite_eq_left (residue (permit_free allowed j)),le_refl]
  have below : TriplingAgreementBelowWith V P 1 := by
    intro c pos adm cost
    by_cases good : c%16=10
    · have f : c<34522*(a+s*k) := by simpa only [V,ite_eq_left good,show ¬1%16=10 by decide,ite_false] using cost
      exact buy c pos (by omega) f
    · simp only [V,ite_eq_right good,show ¬1%16=10 by decide,ite_false,lt_self_iff_false] at cost
  obtain ⟨y,pos,fee,label⟩ := gSafe_sound hp price below t a s k h (by simp [V])
  exact ⟨y,pos,by omega,label⟩

def tree11852 : NCover :=
  (.fork [2,2,1,2,0,0,3,3,3,0,0,0,0,0,0,0,3,0,0,0,0,3,0,4,2,1,2,2,1,2,1,1,1,2,1,1,3,0,1,2,1,1,3,0,1,2,1,1,3,0,1] [2,1,2,2,1,1,1,1,2,1,2,0,0,3,3,3,0,3,0,0,3,3,0,0,3,3,3,0,3,3,0,0,3,0,4,2,1,2,2,2,1,2,1,2,1,1,1,1,1,1,1,1,1,1,2,1] [2,2,2,0,0,0,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,1,1,1,3,0,0,3,3,3,0,3,3,0,0,3,0,4,2,1,2,2,2,1,2,1,2,1,1,1,1,1,1,1,1,1,1,2,1])

theorem checked11852 : gSafe marks 34522 34522 tree11852 24974619 17915904=true := by decide +kernel

def tree11856 : NCover :=
  (.fork [2,2,2,1,2,1,2,2,1] [] [2,2,0,0,0,0,0,0,3,3,3,3,3,3,0,3,5,1,2,1,1,3,0,3])

theorem checked11856 : gSafe marks 34522 34522 tree11856 32813127 17915904=true := by decide +kernel

def tree11862 : NCover :=
  (.word [2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,0,0,0,0,0,3,0,0,0,3,0,4,2,1,2,2,1,1,1,1,1,1,2,1,2,2,2,1,1,1,1,1,1,2,2,1,2,0,0,3,3,3,3,0,0,3,3,0,3,0,0,3,3,0,0,3,3,3,3,0,0,3,0,4,2,1,2,2,2,1,1,1,1,2,2,1,2,1,2,1,2,2,1,1,1,1,1,1,3,3,3])

theorem checked11862 : gSafe marks 34522 34522 tree11862 24139455 17915904=true := by decide +kernel

def tree11865 : NCover :=
  (.word [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,3,0,0,3,3,0,3,0,0,3,0,4,2,1,2,2,2,2,2,2,2,1,1,1,2,1,1,1,1,2,2,1,1,1,1,1,1,3,3])

theorem checked11865 : gSafe marks 34522 34522 tree11865 18977919 17915904=true := by decide +kernel

def tree11874 : NCover :=
  (.two (.two (.fork [2,2,2,2,2,2,2,2,1,2,1,1,2,1,2,0,0,3,3,2,0,0,0,0,3,0,3,0,3,2,1,2,0,0,3,3,0,3,5,1,2,1,1,1,2,1,2,2,2,1,2,0,0,3,3,3,0,0,3,0,3,0,0,0,0,3,0,3,0,3,2,1,2,0,0,3,3,0,3,5,1,2,1,1,1] [1,1,2,1,2,1,2,1,2,1,2,1,1,3,0] [2,2,1,1,2,2,1,2,1,1,2,1,1,1,1,3]) (.fork [2,0,0,3,0,4,2,1,2,2,2,1,1,1,2,2,2,1,2,1,1,3,0,1,2,2,1,1,3,0,3,0,3,0,0,0,3,0,4,2,1,2,2,1,1,3,0,1] [1,1,2,0,0,3,0,3,0,0,0,0,3,0,0,0,3,0,0,3,3,0,0,3,3,0,3,3,0,3,5,1,2,1,1,1,1,1,1,2,2,1,1,1,1,1,1,3] [2,2,1,1,2,0,0,0,0,0,0,3,0,0,3,0,0,0,3,3,3,0,3,0,3,3,0,3,3,0,3,3,3,3,0,0,0,0,3,3,0,3,5,1,2,1,1,1,2,0,0,3,0,4,2,1,2,2,1,2,1,1,2,1,2,1,2,1,2,1,2,1,1,2,2,2,1,2,2,1,1,2,1,1,3,0,0,0,3,0,3,0,0,3,0,0,3,3,3,3,3,3,3,0,3,5,1,2,1,1,3,0,0,0,3,0,0,3,0,4,2,1,2,2,2,2,1,2,1,2,2,1,1,1,1,2,1,1,1,1,1,2,1,1,2,2,2,1,1,3,0,3,0,0,0,0,3,0,0,0,3,0,0,3,3,0,0,3,3,0,3,3,0,3,5,1,2,1,1,1,1,1,1,2,2,1,1,1,1,1,1,3])) (.fork [0,3,0,0,0,0,0,3,0,0,3,0,0,3,0,4,2,1,2,2,2,2,1,1,2,2,1,1,1,1,1,1,1,2,2,1,1,2,1,2,2,1] [2,2,0,0,0,0,0,0,3,3,0,0,0,0,3,3,3,3,0,3,3,0,3,5,1,2,1,1,1,1,1,2,1,1,1,1] [2,2,2,0,0,0,0,0,0,3,3,0,3,3,3,0,3,3,3,3,0,3,5,1,2,1,1,2,1,1,1,1,1,1]))

theorem checked11874 : gSafe marks 34522 34522 tree11874 33782527 17915904=true := by decide +kernel

def tree11884 : NCover :=
  (.fork [2,2,2,2,0,0,0,0,3,0,3,2,1,2,0,0,3,3,0,3,2,1,2,0,0,3,3,0,3,2,1,2,0,0,3,3,0,3,2,1,2,0,0,3,3,0,3,5,1,2,1,1,3,0,1,2,1,2,0,0,3,3,2,0,4,2,1,2,2,2,1,1,2,1,1,1,1,2,1,2,1,2,1,1,2,0,0,0,0,3,0,3,3,3,2,2,2,1,2,0,0,3,3,3,3,0,3,3,0,3,2,1,2,0,0,3,3,0,3,3,0,3,5,1,2,1,1,1,1,1,1,2,2,2,2,1,2,1,2,1] [2,1,1,3,0] [2,2,2,1,1,1,2,1,1,3])

theorem checked11884 : gSafe marks 34522 34522 tree11884 24719599 17915904=true := by decide +kernel

def tree11931 : NCover :=
  (.word [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,3,0,0,3,0,0,3,3,0,0,0,0,3,0,4,2,1,2,2,1,2,1,2,1,2,1,1,1,2,1,1,1,2,2,1,1,1,1,2,1,1,2,2,1,1,3,0,3,3])

theorem checked11931 : gSafe marks 34522 34522 tree11931 57795711 35831808=true := by decide +kernel

def tree11947 : NCover :=
  (.fork [2,0,0,3,0,4,2,1,2,2,2,1,1,1,2,2,1,1,2,2,1] [2,0,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1] [2,0,0,3,0,3,0,0,0,3,3,3,0,3,0,3,3,3,0,3,5,1,2,1,1,2,2,1,2,2,1,2,2,1,2,1,1,2,1,1,1])

theorem checked11947 : gSafe marks 34522 34522 tree11947 69138559 35831808=true := by decide +kernel

def tree12065 : NCover :=
  (.two (.two (.word [2,2,1,2,2,2,2,1,2,1,2,2,2,1,1,1]) (.word [2,2,1,2,2,0,0,0,0,3,0,0,0,3,0,4,2,1,2,2,1,1,1,1,1,1,1,1,1,2,1,2,2,1,1,1,1])) (.fork [2,2,1,2,2,0,0,0,0,3,0,0,0,3,0,4,2,1,2,2,1,1,1,1,1,1,1,1,1,2,1,2,2,1,1,2,0,0,0,0,3,0,3,0,3] [1,1,1,1,1,2,1,1,3,0,3] [0,3,3,3,3,0,0,0,3,3,0,3,0,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,1,2,2,2,1,2,0,0,3,3,3,3,0,0,3,0,4,2,1,2,2,2,1,1,1,1,2,5,1,2,1,1,2,2,2,2,2,1,2,1,1,1,1,1,1,3,0,3]))

theorem checked12065 : gSafe marks 34522 34522 tree12065 162983067 107495424=true := by decide +kernel

def tree12066 : NCover :=
  (.fork [2,2,1,2,2,0,0,0,0,3,0,0,0,3,0,4,2,1,2,2,1,1,3,0,1,2,1,1,3,0,1,2,1,1,3,0,1,3,3,2,2,2,1,1,3,0,3,3,0,3,3,2,2,1,2,0,0,3,3,3,0,0,0,0,3,0,3,0,3,3,3,0,3,5,1,2,1,1,3,0,1] [2,2,1,1,3,0,3] [2,2,2,2,1,1,2,2,1,1,2,1,2,1,1,3])

theorem checked12066 : gSafe marks 34522 34522 tree12066 198814875 107495424=true := by decide +kernel

def tree12067 : NCover :=
  (.two (.fork [2,2,1,2,2,0,0,0,0,3,0,0,0,3,0,4,2,1,2,2,1,1,1,1,1,1,1,1,2,1,2,2,1,1,3,0,1,2,1,1,3,0,1] [] [0,3,3,3,3]) (.fork [2,2,1,2,2,2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,0,0,0,3,0,3,3,3,2,2,2,1,2,0,0,3,3,3,3,0,3,0,3,3,3,0,0,3,0,4,2,1,2,2,2,1,1,2,1,2,2,2,1,1,2,1,2,1,2,2,1,1,1,2,1,1,3,0,1,2,2,2,2,1,1,3,0,3,3,3,0,3,3,0,3] [1,1,3,3,3] [2,2,1,1,3,0,3,0,0,3,3,0,0,3,0,3,3,3,0,0,3,0,4,2,1,2,2,2,1,1,2,1,2,1,1,1,1,1,2,1,2,2,0,0,0,0,3,0,3,0,3,3,3,0,0,3,3,0,3,3,0,3,5,1,2,1,1,1,1,1,1,2,2,1,2,1,1,3]))

theorem checked12067 : gSafe marks 34522 34522 tree12067 187537179 107495424=true := by decide +kernel

def tree12068 : NCover :=
  (.fork [2,2,1,2,2,2,2,2,2,2,1,2,1,1,3,0,1] [0,0,0,3,0,0,0,0,3,0,0,3,0,0,3,3,0,0,3,3,3,3,0,3,5,1,2,1,1,2,1,1,2,1,1,3,0,3] [2,2,0,0,0,0,3,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,2,0,0,3,0,0,3,0,3,3,3,0,3,0,0,0,0,0,3,3,3,0,3,5,1,2,1,1,2,2,2,2,1,2,2,1,1,2,1,1,1,2,1,2,1,2,2,1,1,3,0,3])

theorem checked12068 : gSafe marks 34522 34522 tree12068 113994523 107495424=true := by decide +kernel

def tree12069 : NCover :=
  (.word [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,3,0,0,3,0,3,0,0,3,0,0,3,0,4,2,1,2,2,2,2,1,1,2,1,1,2,2,2,1,2,1,2,1,1,1,1,1,1,2,1,1,3,0,0,0,0,0,3,3,3,3,0,3,0,0,0,0,0,0,0,3,3,3,0,3,5,1,2,1,1,2,2,2,2,1,2,1,1,1,2,1,1,1,1,3])

theorem checked12069 : gSafe marks 34522 34522 tree12069 187759743 107495424=true := by decide +kernel

def tree12120 : NCover :=
  (.word [2,2,1,2,2,2,2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,0,0,0,3,0,0,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,1,1,2,1,1,3])

theorem checked12120 : gSafe marks 34522 34522 tree12120 515286811 429981696=true := by decide +kernel

def tree12142 : NCover :=
  (.word [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,3,0,0,3,0,0,3,3,0,0,0,0,3,0,4,2,1,2,2,1,2,1,2,1,2,1,1,1,2,1,1,1,2,2,1,1,1,1,2,1,1,2,2,1,2,1,1,3])

theorem checked12142 : gSafe marks 34522 34522 tree12142 649020543 429981696=true := by decide +kernel

def tree12144 : NCover :=
  (.word [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,3,0,0,3,0,0,3,3,0,0,0,0,3,0,4,2,1,2,2,1,2,1,2,1,2,1,1,1,2,1,1,1,2,2,1,1,1,1,2,1,1,2,2,1,2,1,1,3])

theorem checked12144 : gSafe marks 34522 34522 tree12144 792347775 429981696=true := by decide +kernel

def tree12155 : NCover :=
  (.word [2,2,2,2,2,2,2,1,2,1,1,2,2,2,1,2,0,0,3,3,3,3,0,0,3,0,0,3,0,0,3,0,3,3,0,0,3,0,0,3,3,0,3,5,1,2,1,1,1,2,2,2,2,1,1,1,2,1,2,1,2,1,1,3])

theorem checked12155 : gSafe marks 34522 34522 tree12155 772171903 429981696=true := by decide +kernel

def tree12156 : NCover :=
  (.word [2,2,2,2,2,2,2,1,2,1,1,2,2,2,1,2,0,0,3,3,3,3,0,0,3,0,0,3,0,0,3,0,3,3,0,0,3,0,0,3,3,0,3,5,1,2,1,1,1,2,2,2,2,1,1,1,2,1,2,1,2,1,1,3])

theorem checked12156 : gSafe marks 34522 34522 tree12156 485517439 429981696=true := by decide +kernel

def tree12175 : NCover :=
  (.word [2,2,2,2,2,2,2,1,2,1,2,1,2,1,1,2,0,0,0,0,3,0,3,3,0,0,3,3,0,0,3,3,0,0,0,3,3,0,3,3,0,3,5,1,2,1,1,1,1,1,1,3,0])

theorem checked12175 : gSafe marks 34522 34522 tree12175 2384852095 1289945088=true := by decide +kernel

def tree12176 : NCover :=
  (.word [2,2,1,2,2,2,2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,0,0,0,3,0,0,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,1,1,2,1,1,3])

theorem checked12176 : gSafe marks 34522 34522 tree12176 1661904667 1289945088=true := by decide +kernel

/-- The strict integral source bound following the twenty substitutions. -/
noncomputable def rank (keep : ℕ → Prop) (c : ℕ) : ℕ := by
  classical
  exact if keep c then c else 61371*endpoint c

theorem rank_bounds (keep : ℕ → Prop) (c : ℕ) : c≤rank keep c ∧ rank keep c≤61371*endpoint c := by
  classical
  have lower := endpoint_lower c
  unfold rank
  split <;> constructor <;> omega

/-- Transport the already verified coupled comparison to the new integer fee. -/
private noncomputable def rescaled (keep : ℕ → Prop) (c : ℕ) : ℕ := 196609*rank keep c/61371

private theorem rescaled_le (keep : ℕ → Prop) (c : ℕ) : rescaled keep c≤196609*endpoint c := by
  calc
    rescaled keep c ≤ (196609*(61371*endpoint c))/61371 :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (rank_bounds keep c).2)
    _ = 196609*endpoint c := by
      rw [show 196609*(61371*endpoint c)=(196609*endpoint c)*61371 by ring,
        Nat.mul_div_cancel _ (by decide : 0<61371)]

private theorem triple (keep : ℕ → Prop) : TriplePrices (rescaled keep) := by
  intro j
  have h := TriplingOneFamilyCoupledQuarter.rank_triple_prices (fun _ => False) j
  simp only [TriplingOneFamilyCoupledQuarter.rank,ite_false] at h
  exact ⟨(rescaled_le keep _).trans h.1,(rescaled_le keep _).trans h.2.1,
    (rescaled_le keep _).trans h.2.2⟩

private theorem below_rescaled (keep : ℕ → Prop) {P : ℕ → Prop} {B : ℕ}
    (below : TriplingAgreementBelowWith (rank keep) P B) :
    TriplingAgreementBelowWith (rescaled keep) P B := by
  intro c pos adm lt
  apply below c pos adm
  by_contra h
  have ge : rank keep B≤rank keep c := by omega
  have rev : rescaled keep B≤rescaled keep c := Nat.div_le_div_right (Nat.mul_le_mul_left 196609 ge)
  exact (Nat.not_lt_of_ge rev) lt

private theorem scaled_budget (keep : ℕ → Prop) {D B : ℕ} (h : 61371*D<rank keep B) :
    196609*D<rescaled keep B := by
  change 196609*D+1 ≤ (196609*rank keep B)/61371
  apply (Nat.le_div_iff_mul_le (by decide : 0<61371)).mpr
  omega

theorem ternary45 (keep : ℕ → Prop) {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (pos : 0<B) (adm : B%9=1) (below : TriplingAgreementBelowWith (rank keep) P B)
    (height : 3^45∣32*B-5) : Comparison P B := by
  obtain ⟨q,hq⟩ := height
  have shape : 32*B=3^(43+2)*q+5 := by
    calc
      32*B=(32*B-5)+5 := (Nat.sub_add_cancel (by clear * - pos; omega)).symm
      _=3^(43+2)*q+5 := by rw [hq]
  have pq : 0<q := by
    clear * - shape
    by_contra h
    have z : q=0 := Nat.eq_zero_of_not_pos h
    simp only [z,Nat.mul_zero,Nat.zero_add] at shape
    omega
  have paid : 61371*(162*(2^43*q))<B := by
    clear * - shape pq
    have co : 32*(61371*(162*2^43))<3^(43+2) := by decide +kernel
    have middle : 32*(61371*(162*(2^43*q)))<3^(43+2)*q := by
      simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right co pq
    exact Nat.lt_of_mul_lt_mul_left (show 32*(61371*(162*(2^43*q)))<32*B by
      rw [shape]; exact lt_of_lt_of_le middle (Nat.le_add_right _ _))
  exact coupled_price_comparison hp (below_rescaled keep below) (triple keep) adm
    (by decide : 9≤43) pq shape (scaled_budget keep (paid.trans_le (rank_bounds keep B).1))

theorem preceding_coefficient : 3^(42+2)<32*(61371*(162*2^42)) := by decide +kernel

/-- A paid label discharged using only cheaper ranked comparisons. -/
def Return (keep : ℕ → Prop) (P : ℕ → Prop) (c : ℕ) : Prop :=
  (∀ x, 0<x → x%9=1 → rank keep x<c → Comparison P x) → Comparison P c

theorem outside {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {useAt : ℕ → ℕ → Prop} {replaced keep : ℕ → Prop}
    (step : SourceStep P useAt) (replacement : ∀ n, 1<n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → ¬replaced n → 0<c ∧ c%9=1 ∧ c<61371*n)
    (accounted : ∀ c, Needed useAt replaced c → keep c ∨ Return keep P c)
    {B : ℕ} (pos : 0<B) (high : ¬keep B)
    (below : TriplingAgreementBelowWith (rank keep) P B) : Comparison P B := by
  have segment : ∀ x, 0<x → x≤endpoint B → (P x ↔ P 1) := by
    apply TriplingAffineRoute.initial_segment_of_integer_descent
    intro x hx bound
    by_cases r : replaced x
    · exact replacement x (by omega) r
    · apply step x (by omega)
      intro c used
      obtain ⟨cp,ca,fee⟩ := budget x c used r
      have wallet : c<rank keep B := by
        simpa only [rank,ite_eq_right high] using (lt_of_lt_of_le fee (Nat.mul_le_mul_left 61371 bound))
      rcases accounted c ⟨x,by omega,used,r⟩ with cheap | rule
      · apply below c cp ca
        simpa only [rank,ite_eq_left cheap] using wallet
      · exact rule (fun y py ay lt => below y py ay (lt_trans lt wallet))
  obtain ⟨⟨u,pu,bu,lu⟩,⟨v,pv,bv,lv⟩⟩ := endpoint_labels hp pos
  exact lu.trans (((segment u pu bu).trans (segment v pv bv).symm).trans lv.symm)

theorem agreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {useAt : ℕ → ℕ → Prop} {replaced keep : ℕ → Prop}
    (step : SourceStep P useAt) (replacement : ∀ n, 1<n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → ¬replaced n → 0<c ∧ c%9=1 ∧ c<61371*n)
    (accounted : ∀ c, Needed useAt replaced c → keep c ∨ Return keep P c)
    (remaining : ∀ B, 0<B → B%9=1 → keep B → ¬3^45∣32*B-5 →
      TriplingAgreementBelowWith (rank keep) P B → Comparison P B)
    {b : ℕ} (pos : 0<b) (adm : b%9=1) : Comparison P b := by
  apply TriplingLowClockRank.agreement_of_rank_step (V:=rank keep) _ pos adm
  intro B pb hb below
  by_cases height : 3^45∣32*B-5
  · exact ternary45 keep hp pb hb below height
  by_cases cheap : keep B
  · exact remaining B pb hb cheap height below
  · exact outside hp step replacement budget accounted pb cheap below

#print axioms physical_descent
#print axioms checked11852
#print axioms checked11856
#print axioms checked11862
#print axioms checked11865
#print axioms checked11874
#print axioms checked11884
#print axioms checked11931
#print axioms checked11947
#print axioms checked12065
#print axioms checked12066
#print axioms checked12067
#print axioms checked12068
#print axioms checked12069
#print axioms checked12120
#print axioms checked12142
#print axioms checked12144
#print axioms checked12155
#print axioms checked12156
#print axioms checked12175
#print axioms checked12176
#print axioms ternary45
#print axioms preceding_coefficient
#print axioms outside
#print axioms agreement
end CollatzConjecture.TriplingOneFamilyTargetedSources
