import Collatz.Community.Ledger.OneFamilySparseFirstUpper

namespace CollatzConjecture.OneFamilySparseBoundarySection

open OriginalSparseFirstFailure (Sparse upper)
open OneFamilySparseEqualCapSwitch (Same Earlier)
open OneFamilySparseActiveSection (Dies Smaller successor)
open OneFamilyComponentMinimum (joined_label joined_step ComponentMin)
private abbrev J := OneFamilyComponentMinimum.Joined

def Direct (m x : ℕ) : Prop :=
  ∃ y, 0 < y ∧ y < m ∧ OneFamilyComponentMinimum.Joined x y

def PriorUpper (b x : ℕ) : Prop :=
  ∃ c, 0 < c ∧ Sparse c ∧ c < b ∧ OneFamilyComponentMinimum.Joined x (upper c)

def Lowers (b m : ℕ) : Prop := ∀ c, 0 < c → Sparse c → c < b → Direct m c

def ReachesBelow (b m x : ℕ) : Prop := ∃ y, 0 < y ∧ y < m ∧ Same b x y

private theorem ordinary {b x y : ℕ} (j : J x y) : Same b x y :=
  fun _ inv _ => joined_label inv j

private theorem no_direct {m : ℕ} (hm : ComponentMin m) : ¬Direct m m := by
  rintro ⟨y,py,lt,join⟩
  exact Nat.not_lt_of_ge (hm y py join) lt

/-- When each prior lower arm reaches below m ordinarily, one prior upper suffices. -/
theorem reaches_iff {b m x : ℕ} (lower : Lowers b m) :
    ReachesBelow b m x ↔ Direct m x ∨ PriorUpper b x := by
  classical
  constructor
  · rintro ⟨y,py,lt,reach⟩
    by_contra none
    have old : Earlier b (J x) := by
      intro c pc sc cb
      obtain ⟨z,pz,small,lowerJoin⟩ := lower c pc sc cb
      apply iff_of_false
      · intro lc
        exact none (Or.inl ⟨z,pz,small,(joined_label (joined_step x) lowerJoin).mp lc⟩)
      · intro uc
        exact none (Or.inr ⟨c,pc,sc,cb,uc⟩)
    have same := reach _ (joined_step x) old
    exact none (Or.inl ⟨y,py,lt,same.mp (show J x x from ⟨0,0,rfl⟩)⟩)
  · rintro (⟨y,py,lt,j⟩ | ⟨c,pc,sc,cb,j⟩)
    · exact ⟨y,py,lt,ordinary j⟩
    · obtain ⟨y,py,lt,k⟩ := lower c pc sc cb
      refine ⟨y,py,lt,fun _ inv old => ?_⟩
      exact (joined_label inv j).trans ((old c pc sc cb).symm.trans (joined_label inv k))

theorem lowers_of_le {b m : ℕ} (bound : b ≤ 8*m+2) : Lowers b m := by
  intro c _ sc lt
  have path := OneFamilySparseFirstUpper.lower_clocks sc
  refine ⟨(c-2)/8,path.1,?_,4,1,path.2.symm⟩
  have pos := path.1
  omega

private theorem no_prior_iff {b m : ℕ} (hm : ComponentMin m) (lower : Lowers b m) :
    ¬Smaller b m ↔ ¬PriorUpper b m := by
  change ¬ReachesBelow b m m ↔ _
  rw [reaches_iff lower]
  exact ⟨fun h a => h (Or.inr a),fun h a => a.elim (no_direct hm) h⟩

/-- At the boundary, m is in the lower ordinary component. The upper arm must already
have an ordinary or one-earlier-edge route to a smaller positive. -/
theorem boundary_iff {b m : ℕ} (above_one : (1 : ℕ) < m) (hm : ComponentMin m) (sb : Sparse b)
    (eq : b = 8 * m + 2) :
    Dies b m ↔ ¬PriorUpper b m ∧ (Direct m (upper b) ∨ PriorUpper b (upper b)) := by
  have pb : 0<b := by omega
  have lower : Lowers b m := lowers_of_le (by omega)
  have j : J m b := by
    have clocks := (OneFamilySparseFirstUpper.lower_clocks sb).2
    rw [show (b-2)/8=m by omega] at clocks
    exact ⟨1,4,clocks⟩
  constructor
  · intro death
    refine ⟨(no_prior_iff hm lower).mp death.2.1,(reaches_iff lower).mp ?_⟩
    obtain ⟨y,py,lt,new⟩ := death.2.2
    rcases (successor pb sb).mp new with old | ⟨_,uy⟩ | ⟨_,by'⟩
    · exact False.elim (death.2.1 ⟨y,py,lt,old⟩)
    · exact ⟨y,py,lt,uy⟩
    · exact False.elim (death.2.1 ⟨y,py,lt,fun P inv earlier =>
        (joined_label inv j).trans (by' P inv earlier)⟩)
  · rintro ⟨untouched,ground⟩
    obtain ⟨y,py,lt,uy⟩ := (reaches_iff lower).mpr ground
    exact ⟨by omega,(no_prior_iff hm lower).mpr untouched,y,py,lt,
      (successor pb sb).mpr (Or.inr (Or.inl ⟨ordinary j,uy⟩))⟩

/-- In the strict range, the first physical upper incidence both forces and is forced
by the assigned death price. -/
theorem strict_iff {b m : ℕ} (above_one : (1 : ℕ) < m) (hm : ComponentMin m) (low : b < 8 * m + 2) :
    Dies b m ↔ IsLeast {c : ℕ | 0 < c ∧ Sparse c ∧ OneFamilyComponentMinimum.Joined m (upper c)} b := by
  constructor
  · intro death
    obtain ⟨member,first⟩ := OneFamilySparseFirstUpper.first_upper death low
    exact ⟨member,fun c ⟨pc,sc,j⟩ => first c pc sc j⟩
  · rintro ⟨⟨pb,sb,j⟩,first⟩
    have none : ¬PriorUpper b m := by
      rintro ⟨c,pc,sc,cb,k⟩
      exact Nat.not_lt_of_ge (first ⟨pc,sc,k⟩) cb
    refine ⟨by omega,(no_prior_iff hm (lowers_of_le (by omega))).mpr none,?_⟩
    exact (reaches_iff (lowers_of_le (by omega : b+1 ≤ 8*m+2))).mpr
      (Or.inr ⟨b,pb,sb,by omega,j⟩)

#print axioms reaches_iff
#print axioms lowers_of_le
#print axioms boundary_iff
#print axioms strict_iff

end CollatzConjecture.OneFamilySparseBoundarySection
