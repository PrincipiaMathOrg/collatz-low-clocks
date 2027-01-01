import Collatz.Community.Ledger.TriplingJoint214PartialRank

/-! The six raw parent progressions and the six physical comparison callbacks
are interchangeable at the original parent and at the same combined rank. -/
namespace CollatzConjecture.TriplingJoint214PartialRank
open TriplingProfile214
open private parameters from Collatz.Community.Ledger.TriplingClockTwoNineReduction
open private finiteUpper_phase_cases from Collatz.Ledger.TriplingFiniteUpperComplement

set_option maxHeartbeats 1200000

def sixProfiles : List (ℕ × ℕ × ℕ) := TriplingJoint224225Seven.profiles.filter (fun p => p != (2,1,4))

theorem six_profile_list : sixProfiles=[(2,1,3),(2,3,5),(3,0,3),(3,1,3),(3,1,4),(3,2,5)] := by decide +kernel

/-- A remaining-six helper has its literal numerical price from every parent. -/
theorem paid_six_iff {b c : ℕ} (ac : c%9=1) (hc : six c=true) : rank c<rank b ↔ c<rank b := by
  rw [raw_six ac hc]

/-- Both the parent budget and the helper price are raw on six-to-six calls. -/
theorem six_to_six_iff {b c : ℕ} (ab : b%9=1) (hb : six b=true) (ac : c%9=1) (hc : six c=true) :
    rank c<rank b ↔ c<b := by rw [raw_six ab hb,raw_six ac hc]

/-- An old cheap 214 helper can become expensive at a surviving six parent. -/
theorem six_parent_reverse_price_witness :
    TriplingJoint224225Seven.rank 43498 < TriplingJoint224225Seven.rank 43534 ∧
    rank 43534 = 43534 ∧ rank 43498 = 750818978 := by decide +kernel

private theorem F_on_seven {g d D u v : ℕ} (hm : (g,d,D)∈TriplingJoint224225Seven.profiles)
    (ou : u%2=1) (ov : v%2=1) (adm : (2^d*u)%9=1) (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%144=10 ↔ (g,d,D)=(2,1,4) := by
  change (g,d,D) ∈ [(2,1,3),(2,1,4),(2,3,5),(3,0,3),(3,1,3),(3,1,4),(3,2,5)] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with h|h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl⟩ <;> norm_num at adm shape ⊢ <;> omega

theorem six_iff_physical {g d D u v : ℕ} (ou : u%2=1) (ov : v%2=1) (adm : (2^d*u)%9=1)
    (hg : 2≤g) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    six (2^d*u)=true ↔ (g,d,D)∈sixProfiles := by
  have fs := TriplingJoint224225Seven.free_iff_profile ou ov adm hg phase shape
  change _ ↔ (g,d,D) ∈ TriplingJoint224225Seven.profiles.filter (fun p => p != (2,1,4))
  simp only [List.mem_filter,bne_iff_ne]
  constructor
  · intro hs
    have hm := fs.mp ((free_iff_six_or_F adm).mpr (Or.inl hs))
    exact ⟨hm,fun h => six_not_F hs ((F_on_seven hm ou ov adm shape).mpr h)⟩
  · rintro ⟨hm,hn⟩
    exact ((free_iff_six_or_F adm).mp (fs.mpr hm)).resolve_right (fun h => hn ((F_on_seven hm ou ov adm shape).mp h))

def SixPhysical (P : ℕ → Prop) : Prop := ∀ B d u g v, (pr : TriplingFiniteUpperParameters B d u g v) →
  B%9=1 → (g,d,triplingFiniteUpperPhase d u)∈sixProfiles → TriplingAgreementBelowWith rank P B → (P u↔P v)

theorem six_callbacks_iff {P : ℕ → Prop} (hp : ∀ n, P n↔P (shortcutStep n)) :
    (∀ b, 0<b → b%9=1 → six b=true → TriplingAgreementBelowWith rank P b → Q P b) ↔ SixPhysical P := by
  constructor
  · intro raw B d u g v pr adm mem below
    have h := @six_iff_physical g d (triplingFiniteUpperPhase d u) u v (Nat.odd_iff.mp pr.odd_u)
      (Nat.odd_iff.mp pr.odd_v) (pr.base ▸ adm) pr.halving_ge (finiteUpper_phase_cases d u) pr.upper
    apply (triplingFiniteUpper_comparison hp pr).mp
    exact raw B (pr.base ▸ Nat.mul_pos (Nat.pow_pos (by decide)) pr.odd_u.pos) adm (pr.base ▸ h.mpr mem) below
  · intro phys B pB aB h6 below
    have fr := (free_iff_six_or_F aB).mpr (Or.inl h6)
    obtain ⟨d,u,g,v,pr⟩ := parameters pB aB (TriplingJoint224225Seven.free_parts.mp fr).1
    apply (triplingFiniteUpper_comparison hp pr).mpr
    apply phys B d u g v pr aB _ below
    apply (six_iff_physical (Nat.odd_iff.mp pr.odd_u) (Nat.odd_iff.mp pr.odd_v) (pr.base ▸ aB)
      pr.halving_ge (finiteUpper_phase_cases d u) pr.upper).mp
    simpa only [← pr.base] using h6

theorem retained_excluded {P : ℕ → Prop} (cert : TriplingJoint224225Seven.Certified)
    (hp : ∀ n,P n↔P (shortcutStep n)) {B d u g v : ℕ} (pr : TriplingFiniteUpperParameters B d u g v)
    (adm : B%9=1) (out : (g,d,triplingFiniteUpperPhase d u)∉TriplingJoint224225Seven.profiles)
    (below : TriplingAgreementBelowWith rank P B) : P u↔P v := by
  have nc : ¬TriplingJoint224225Seven.Free B := by
    intro free; apply out
    rw [pr.base] at free adm
    exact (TriplingJoint224225Seven.free_iff_profile (Nat.odd_iff.mp pr.odd_u) (Nat.odd_iff.mp pr.odd_v)
      adm pr.halving_ge (finiteUpper_phase_cases d u) pr.upper).mp free
  exact TriplingJoint224225Seven.excluded_physical cert hp pr adm out (below_charged nc below)

#print axioms six_callbacks_iff
#print axioms retained_excluded
end CollatzConjecture.TriplingJoint214PartialRank
