import Collatz.Community.Ledger.B09RankProgression
import Collatz.Community.Ledger.B09RankSeventeen

/-! One explicit remaining descent statement, with a strict cutoff
even for the single extra argument. The only other assumption is
one earlier Q at the 91 address. -/
namespace CollatzConjecture.B09RankOneStep
open AdjacentSmoothTransport B09BottomDescent B09RankProgression B09RankSeventeen
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000

def Needed (W k : ℕ) := 0<k ∧ (8*k-3≤band W ∨ Extra W (8*k-3))

def Step (P : ℕ → Prop) (W : ℕ) :=
  ∀ k, Needed W k →
    ∃ z, Cheap (min (8*k-3) (band W+1)) z ∧ (P (54*k-19) ↔ P z)

def earlier (j : ℕ) := 203707+248832*j

theorem address (j : ℕ) : 0<earlier j ∧ Bottom (earlier j) ∧ earlier j<b9 j := by
  unfold earlier Bottom b9;omega

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

/-- The earlier row is the address from Chat 9's B09OddPrice.transfer.
We spell out its proof to require just this one comparison. -/
theorem swap {j : ℕ} (hit : Q P (earlier j)) :
    P (48341+59049*j) ↔ P (3*(48341+59049*j)-1) := by
  have l := shortcutLabel_add_mul_of_eq (k:=10) (r:=955) (y:=227) (c:=5)
    (β:=9216) (γ:=2187) (u:=9) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (22+27*j)
  have r := shortcutLabel_add_mul_of_eq (k:=10) (r:=8594) (y:=680) (c:=4)
    (β:=82944) (γ:=6561) (u:=81) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (22+27*j)
  unfold Q earlier at hit
  rw [show 203707+248832*j=955+9216*(22+27*j) by omega,l,
      show 9*(955+9216*(22+27*j))-1=8594+82944*(22+27*j) by omega,r,
      show 227+2187*(22+27*j)=48341+59049*j by omega,
      show 680+6561*(22+27*j)=3*(48341+59049*j)-1 by omega] at hit
  exact hit

theorem common {W : ℕ} (step : Step P W) :
    B09RankInterval.Through P (band W) := by
  apply ofDescent inv
  intro k p h
  have e := step k ⟨p,Or.inl h⟩
  rwa [min_eq_left (by omega : 8*k-3≤band W+1)] at e

theorem extra {W : ℕ} (step : Step P W) : Point P W := by
  intro v cond
  obtain ⟨b,l⟩ := size cond
  obtain ⟨k,p,rfl⟩ : ∃ k, 0<k ∧ v=8*k-3 := ⟨(v+3)/8,by omega,by omega⟩
  obtain ⟨z,⟨pos,cost⟩,link⟩ := step k ⟨p,Or.inr cond⟩
  have t := common inv step
  have one := B09RankInterval.interval inv t pos (by omega)
  have small : 3*(8*k-3)+3<4*(band W+1) := by
    unfold Extra at cond;unfold band;clear * - cond;omega
  rw [←identify inv p,link,one]
  exact (B09RankInterval.interval inv t (by omega) (Or.inl small)).symm

theorem single {j : ℕ} (hit : Q P (earlier j))
    (step : Step P (48341+59049*j)) : Q P (b9 j) := by
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*j)=48341+59049*j-1 by omega,
      show 2+(48339+59049*j)=48341+59049*j by omega]
  exact B09RankSeventeen.roll inv (by omega) (by omega) (swap inv hit)
    (common inv step) (extra inv step)

theorem b09 {j : ℕ} (paid : Paid P (b9 j))
    (step : Step P (48341+59049*j)) : Q P (b9 j) := by
  obtain ⟨p,b,l⟩ := address j
  exact single inv (paid _ p b l) step

#print axioms address
#print axioms swap
#print axioms common
#print axioms extra
#print axioms single
#print axioms b09
end CollatzConjecture.B09RankOneStep
