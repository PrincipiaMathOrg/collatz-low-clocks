import Collatz.Community.Ledger.RayGapWallet

/-! Negative height-two prefixes survive both price changes, for *any* protected
set. The two price definitions here use the Ledger formulas of Row314PrepaidRank
and Row314CertifiedBudgetRank. They are separate from the Ledger namespaces to
keep this file compatible with the Community aggregate. -/
namespace CollatzConjecture.RayGapTransfer
open Row314CommonRank (Below parent)
open ThreeLowPairRank (Q)
namespace Prepaid
def Certificate (W : ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    (∀ c, 0<c → c%9=1 → W c<b → Q P c) → Q P b

noncomputable def weight (W : ℕ → ℕ) (b : ℕ) : ℕ := by
  classical
  exact if b≤W b ∧ Certificate W b then b else W b

theorem at_prepaid {W : ℕ → ℕ} {b : ℕ} (floor : b≤W b) (cert : Certificate W b) :
    weight W b=b := by classical simp [weight,floor,cert]

theorem le_old (W : ℕ → ℕ) (b : ℕ) : weight W b≤W b := by
  classical
  unfold weight
  split <;> rename_i h
  · exact h.1
  · exact le_rfl

end Prepaid
namespace Certified
def Supports (W : ℕ → ℕ) (x k : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    (∀ y, 0<y → y%9=1 → W y<k → Q P y) → Q P x

private def Candidate (W : ℕ → ℕ) (M : ℕ → Prop) (x k : ℕ) : Prop :=
  k=W x ∨ M x ∧ Supports W x k

private theorem inhabited (W : ℕ → ℕ) (M : ℕ → Prop) (x : ℕ) :
    ∃ k, Candidate W M x k := ⟨W x,Or.inl rfl⟩

noncomputable def budget (W : ℕ → ℕ) (M : ℕ → Prop) (x : ℕ) : ℕ := by
  classical exact Nat.find (inhabited W M x)

private theorem attained (W : ℕ → ℕ) (M : ℕ → Prop) (x : ℕ) :
    Candidate W M x (budget W M x) := by classical exact Nat.find_spec (inhabited W M x)

private theorem least {W : ℕ → ℕ} {M : ℕ → Prop} {x k : ℕ} (h : Candidate W M x k) :
    budget W M x≤k := by classical exact Nat.find_min' (inhabited W M x) h

def Discounted (W : ℕ → ℕ) (M : ℕ → Prop) (x : ℕ) : Prop :=
  M x ∧ Supports W x (budget W M x)

/-- The even value records a proved comparison. An unchanged caller at
    the same budget has odd value, so it can buy that discharged comparison. -/
noncomputable def weight (W : ℕ → ℕ) (M : ℕ → Prop) (x : ℕ) : ℕ := by
  classical exact if Discounted W M x then 2*budget W M x else 2*W x+1

theorem ceiling (W : ℕ → ℕ) (M : ℕ → Prop) (b : ℕ) : weight W M b≤2*W b+1 := by
  classical
  have h : budget W M b ≤ W b := least (Or.inl rfl)
  unfold weight
  split <;> omega

end Certified
noncomputable abbrev old := Row314CrossedFloorBatchCriterion.weight
noncomputable abbrev previous := Prepaid.weight old
noncomputable abbrev rank (live : ℕ → Prop) :=
  Certified.weight previous (fun c => ¬live c)

/-- A previous fee has either been kept or is the budget of a proof.
The new fee additionally records whether a proof is available at that budget. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (live : ℕ → Prop) {b : ℕ} (paid : Below old P b → Q P b) :
    Below (rank live) P b → Q P b := by
  classical
  have prior : Below previous P b → Q P b := by
    intro h
    by_cases cut : b≤old b ∧ Prepaid.Certificate old b
    · apply cut.2 P inv
      intro c cp cu fee
      have eq : previous b=b := Prepaid.at_prepaid cut.1 cut.2
      exact h c cp cu ((Prepaid.le_old old c).trans_lt (fee.trans_eq eq.symm))
    · apply paid
      intro c cp cu fee
      have eq : previous b=old b := by simp [previous,Prepaid.weight,cut]
      exact h c cp cu ((Prepaid.le_old old c).trans_lt (fee.trans_eq eq.symm))
  have cap (c : ℕ) : rank live c≤2*previous c+1 :=
    Certified.ceiling previous (fun x => ¬live x) c
  intro below
  by_cases disc : Certified.Discounted previous (fun x => ¬live x) b
  · apply disc.2 P inv
    intro c cp cu fee
    have eq : rank live b=2*Certified.budget previous (fun x => ¬live x) b := by
      simp [rank,Certified.weight,disc]
    exact below c cp cu (by have := cap c;omega)
  · apply prior
    intro c cp cu fee
    have eq : rank live b=2*previous b+1 := by simp [rank,Certified.weight,disc]
    exact below c cp cu (by have := cap c;omega)

variable (live : ℕ → Prop)
abbrev B (z : ℕ) := RayGapWallet.B z
theorem full_step {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (z : ℕ) : Below (rank live) P (B z) → Q P (B z) :=
  pay inv live (RayGapWallet.support z P inv)

abbrev point (v : ℕ) := 48158230212370+169075682574336*v

theorem by_divisibility {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {v : ℕ} (dvd : 32768 ∣ 27*(8938342108+31381059609*v)+2049) :
    Below (rank live) P (point v) → Q P (point v) := by
  obtain ⟨z,_,hz⟩ := RayGapWallet.chart dvd
  have hit : point v=B z := hz
  rw [hit]
  exact full_step live inv z

theorem all_prefixes {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {v t N : ℕ} (eq : 27*(8938342108+31381059609*v)+1=2048*t)
    (depth : 4 ≤ N) (bits : 2^N ∣ t+1) :
    Below (rank live) P (point v) → Q P (point v) := by
  have fits : 16 ∣ t+1 := dvd_trans (show 2^4 ∣ 2^N from pow_dvd_pow 2 depth) bits
  obtain ⟨z,hz⟩ := RayGapWallet.negative_index eq fits
  have hit : point v=B z := hz
  rw [hit]
  exact full_step live inv z

theorem contained_in_odd (z : ℕ) :
    11721+262144*z=11721+32768*(8*z) := by ring

#print axioms by_divisibility
#print axioms all_prefixes
#print axioms contained_in_odd


abbrev physical (r : ℕ) := 27023769890578+21134460321792*r
theorem on_ray (z : ℕ) : B z=physical (11721+262144*z) := by
  unfold B RayGapWallet.B physical
  ring

variable (Source Purchased Funded : ℕ → Prop)
def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Source h → ¬Purchased (parent h) →
    (∀ t, parent h=physical t → ¬Funded t) →
    Below (rank live) P (parent h) → Q P (parent h)

theorem guarded {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (h : ℕ) (_src : Source h) (_np : ¬Purchased (parent h))
    (_nf : ∀ t, parent h=physical t → ¬Funded t)
    (z : ℕ) (addr : parent h=physical (11721+262144*z))
    (below : Below (rank live) P (parent h)) : Q P (parent h) := by
  have eq : parent h=B z := addr.trans (on_ray z).symm
  rw [eq] at below ⊢
  exact full_step live inv z below

def Uncovered (P : ℕ → Prop) : Prop :=
  ∀ h, Source h → ¬Purchased (parent h) →
    (∀ t, parent h=physical t → ¬Funded t) →
    (∀ z, parent h≠physical (11721+262144*z)) →
    Below (rank live) P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    Remaining live Source Purchased Funded P ↔ Uncovered live Source Purchased Funded P := by
  constructor
  · intro r h src np nf _ below
    exact r h src np nf below
  · intro r h src np nf below
    classical
    by_cases covered : ∃ z, parent h=physical (11721+262144*z)
    · obtain ⟨z,addr⟩:=covered
      exact guarded live Source Purchased Funded inv h src np nf z addr below
    · exact r h src np nf (fun z addr => covered ⟨z,addr⟩) below


#print axioms pay
#print axioms full_step
#print axioms guarded
#print axioms remaining_iff
end CollatzConjecture.RayGapTransfer
