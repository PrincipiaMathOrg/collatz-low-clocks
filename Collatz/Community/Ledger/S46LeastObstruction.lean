import Collatz.Community.Ledger.S46ProtectedRadius

/-! Minimize on linked pairs. The obstruction concerns every retained site
at the primary address, while the minimized price belongs to its partner.
This discharges the protected-agreement premise of the abstract minimization
in n-f2ffd24930 using the descent from n-934ba23d68. -/
namespace CollatzConjecture.S46LeastObstruction
open Row314CriticalTransfer (Link Same Distinct)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open S46ProtectedRadius (Inside protected_pair_unaffordable)
set_option maxHeartbeats 6000000

variable {α : Type} {T V left : ℕ → ℕ} {d b : ℕ}

def LeastPrice (T left : ℕ → ℕ) (d p : ℕ) : Prop :=
  0 < p ∧ T d < 8 * left p ∧ ∀ q, 0 < q → T d < 8 * left q → p ≤ q

def Preserves (T V left : ℕ → ℕ) (d b : ℕ) : Prop :=
  ∀ p, LeastPrice T left d p → ∀ r s,
    Inside T d (2^40*p) r → Inside T d (2^40*p) s → Same T d V b r s →
    ∀ P, Row314CriticalTransfer.Inv P → Below T P d → (P r ↔ P s)

structure Sites (α : Type) (T V left : ℕ → ℕ) where
  U : α → Prop
  Affordable : α → Prop
  addr : α → ℕ
  partner : α → ℕ
  first : α → ℕ
  label : α → ℕ → Prop
  frame : ∀ u, U u →
    Link T (addr u) V (partner u) ∧ Row314CriticalTransfer.Inv (label u) ∧
    Below T (label u) (addr u) ∧ Below V (label u) (partner u) ∧
    ¬Q (label u) (addr u) ∧ (∀ t, 0<t → t < first u → label u t)
  pinned : ∀ u, U u → Affordable u →
    ∃ q, 0<q ∧ T (addr u) = 8*left q ∧ 2^40*q ≤ first u

variable (S : Sites α T V left)

def Sites.Miss (S : Sites α T V left) (d : ℕ) : Prop :=
  ∀ u, S.U u → S.addr u = d → ¬S.Affordable u

theorem least_obstruction (dt : Distinct T) (dv : Distinct V)
    (L : Link T d V b) (bad : S.Miss d) :
    ∃ d₀ b₀, Link T d₀ V b₀ ∧ S.Miss d₀ ∧ V b₀ ≤ V b ∧
      (∀ g c, Link T g V c → S.Miss g → V b₀ ≤ V c) ∧
      Preserves T V left d₀ b₀ := by
  classical
  let attained := fun k : ℕ => ∃ g c, Link T g V c ∧ S.Miss g ∧ V c = k
  have ex : ∃ k, attained k := ⟨V b,d,b,L,bad,rfl⟩
  obtain ⟨d₀,b₀,L₀,bad₀,eq⟩ := Nat.find_spec ex
  have minimal : ∀ g c, Link T g V c → S.Miss g → V b₀ ≤ V c := by
    intro g c h m
    rw [eq]
    exact Nat.find_min' ex (show attained (V c) from ⟨g,c,h,m,rfl⟩)
  refine ⟨d₀,b₀,L₀,bad₀,minimal d b L bad,minimal,?_⟩
  intro p hp r s hr hs same P inv low
  by_contra fail
  obtain ⟨g,c,hg,_,lt,miss⟩ := protected_pair_unaffordable L₀ dt dv hp.2.2
    hr hs same ⟨P,inv,low,fail⟩ S.U S.Affordable S.addr S.partner S.first S.label
    S.frame S.pinned
  exact lt.not_ge (minimal g c hg miss)

/-- It suffices to find one affordable site at each preserving link. -/
theorem one_site_iff (dt : Distinct T) (dv : Distinct V) :
    (∀ g c, Link T g V c → ∃ u, S.U u ∧ S.addr u = g ∧ S.Affordable u) ↔
    (∀ g c, Link T g V c → Preserves T V left g c →
      ∃ u, S.U u ∧ S.addr u = g ∧ S.Affordable u) := by
  classical
  refine ⟨fun h g c L _ => h g c L,?_⟩
  intro h g c L
  by_contra none
  have miss : S.Miss g := fun u hu e a => none ⟨u,hu,e,a⟩
  obtain ⟨x,y,l,m,_,_,p⟩ := least_obstruction S dt dv L miss
  obtain ⟨u,hu,e,a⟩ := h x y l p
  exact m u hu e a

#print axioms least_obstruction
#print axioms one_site_iff
end CollatzConjecture.S46LeastObstruction
