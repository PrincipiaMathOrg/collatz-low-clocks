import Collatz.Ledger.PowerPairedUnit

/-!
# Fix the low reverse slot and eliminate the witness there

The price equality follows from strictness. On its first branch the
extra missing-middle rule cannot improve on an original crossing.
-/
namespace CollatzConjecture.PowerPairedUnit
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerShortWitness (Missing)
open PowerAdjacentWalk (In)
open PowerAdjacentRules (Slot core src dst Gap Prior adjacent nine gap_iff split_core unique_gap)
open PowerAdjacentRoom (Bridge Walk Input Output)
open PowerPairedHeight (Derive Win Early Allowed)
set_option maxHeartbeats 5000000
set_option maxRecDepth 65000

def low : Slot := (.low,false)
def index (t : Slot → ℕ) : ℕ := core (t low)

variable {P : ℕ → Prop} {d b x z m n i u v w : ℕ} {t : Slot → ℕ}

theorem data (h : In low.1 v) : core v%3 ≠ 0 ∧ core v%4=3 ∧ 4*v=9*core v+1 := by
  have s:=split_core h
  change v%27=16 ∨ v%27=25 at h
  exact ⟨by omega,s⟩

theorem code (h : u%3 ≠ 0) (o : u%4=3) :
    In low.1 ((9*u+1)/4) ∧ core ((9*u+1)/4)=u := by
  constructor
  · change ((9*u+1)/4)%27=16 ∨ ((9*u+1)/4)%27=25
    omega
  unfold core
  omega

theorem unique (i : Inv P) (f : First P m) (l : Early P w) (s : Missing P w)
    (g : Gap P low v) (p : Prior P low v) : core v=tip m w := by
  have h:=least i f l s
  have a:=shape i h
  obtain ⟨b,c⟩:=code h.unit (by omega)
  have q:=paid i f h (min_le_right _ _)
  have g₀ : Gap P low ((9*tip m w+1)/4) := by
    apply (gap_iff i b).mpr
    rw [c]
    exact And.intro q h.missing
  have p₀ : Prior P low ((9*tip m w+1)/4) := by
    intro y e o _
    have d:=data o
    exact (adjacent i (nine o)).1.mpr (h.below _ d.1 (by omega))
  rw [unique_gap g p g₀ p₀,c]

theorem low_gap (a : In low.1 (t low)) (no : ¬Win d b x z m t w) :
    Gap (Derive d b x z m t w) low (t low) := by
  refine ⟨a,.input ?_,fun q => no ⟨_,.inl ?_,q⟩⟩
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨low,rfl⟩))))))
  exact .inr (.inr (.inr (.inr (.inr (.inr ⟨low,rfl⟩)))))

theorem low_prior : Prior (Derive d b x z m t w) low (t low) :=
  fun _ e o q => .walk q (.step (r:=low) e o (.base .seed) .seed)

theorem fixed (hi : 1 < m) (a : In low.1 (t low)) (f : Allowed m w)
    (no : ¬Win d b x z m t w) : index t=tip m w := by
  have r:=PowerPairedStrict.room hi no
  exact unique r.inv r.first r.early (PowerPairedStrict.miss f no) (low_gap a no) low_prior

theorem fixed_price (hi : 1 < m) (a : In low.1 (t low)) (f : Allowed m w)
    (no : ¬Win d b x z m t w) : 4*t low=9*tip m w+1 := by
  rw [←fixed hi a f no]
  exact (split_core a).2

theorem of_bridge (p : Bridge d b x z m t) (w : ℕ) : Win d b x z m t w := by
  obtain ⟨i,n,g,h,k⟩:=p
  exact ⟨n,.inl h,.walk (.input g) k⟩

/-- When the index is the first candidate, w is forced even for
    the common label made from the original strict walks alone. -/
theorem first_iff (hi : 1 < m) (o : m%2=1) (a : In low.1 (t low))
    (e : index t=6*w+1) : Win d b x z m t w ↔ Bridge d b x z m t := by
  refine ⟨fun q => ?_,fun h => of_bridge h w⟩
  by_contra no
  have i:=(PowerPairedHeight.Common.strict (d:=d) (b:=b) (x:=x) (z:=z) (t:=t) hi).1.inv
  have f:=PowerPairedHeight.Common.first hi no
  obtain ⟨v,r,g,p⟩:=PowerPairedHeight.select i f
  have h:=PowerPairedHeight.blocked no g p
  have k:=fixed hi a r h
  unfold tip next at k
  have z₀ : w=v := by omega
  subst w
  exact h q

def Flat (d b x z m : ℕ) (t : Slot → ℕ) (w : ℕ) :=
  ∃ i n, (Input x z m t i ∨ ∃ r, r%2=1 ∧ r<w ∧ i=6*r+1) ∧
    (Output x z m t n ∨ n=6*w+1) ∧ Walk d b x z t i n

theorem flatten (o : w%2=1) (s : 3*w < m) (h : Derive d b x z m t w n) :
    ∃ i, (Input x z m t i ∨ ∃ r, r%2=1 ∧ r<w ∧ i=6*r+1) ∧ Walk d b x z t i n := by
  induction h with
  | input g => exact ⟨_,.inl g,.base .seed⟩
  | single => exact ⟨_,.inl (.inl ⟨by omega,by omega⟩),.base .seed⟩
  | triple => exact ⟨_,.inl (.inl ⟨by omega,s⟩),.base .seed⟩
  | walk _ p ih =>
    obtain ⟨i,r,q⟩:=ih
    exact ⟨_,r,p.sound _ (PowerAdjacentRoom.certify _ _ _ _ _ _) q⟩
  | join a e _ _ _ _ => exact ⟨_,.inr ⟨_,a,e,rfl⟩,.base .seed⟩

theorem flat_iff (o : w%2=1) (s : 3*w < m) :
    Win d b x z m t w ↔ Flat d b x z m t w := by
  constructor
  · rintro ⟨n,h,p⟩
    obtain ⟨i,a,k⟩:=flatten o s p
    exact ⟨i,n,a,h,k⟩
  rintro ⟨i,n,a,h,k⟩
  refine ⟨n,h,.walk ?_ k⟩
  rcases a with g|⟨r,u,l,rfl⟩
  · exact .input g
  exact .join u l (.input (.inl ⟨by omega,by omega⟩)) (.input (.inl ⟨by omega,by omega⟩))

#print axioms data
#print axioms code
#print axioms unique
#print axioms low_gap
#print axioms low_prior
#print axioms fixed
#print axioms fixed_price
#print axioms of_bridge
#print axioms first_iff
#print axioms flatten
#print axioms flat_iff
end CollatzConjecture.PowerPairedUnit
