import Collatz.Community.Ledger.Row314CrossedWordTransport
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.Row314CrossedWordProgressions

open Row314CrossedWordTransport
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd

private theorem canonical : letters.all (fun p => decide (p.2 < 3^20)) = true := by decide +kernel

private theorem power_odd (n : ℕ) : ∃ u : ℕ, (3^20)^n = 2*u+1 := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨3^20*u + (3^20-1)/2,?_⟩
    rw [pow_succ,hu]
    ring

private theorem meet (x y m k : ℕ) (hm : m%2=1) :
    ∃ h j : ℕ, x + m*h = y + 2^k*j := by
  induction k with
  | zero =>
    refine ⟨y,x+(m-1)*y,?_⟩
    have eqn : m-1+1=m := by omega
    have prod := congrArg (fun z : ℕ => z*y) eqn
    simp only [Nat.add_mul,Nat.one_mul] at prod
    simp only [pow_zero,Nat.one_mul]
    omega
  | succ k ih =>
    obtain ⟨h,j,e⟩ := ih
    by_cases even : j%2=0
    · refine ⟨h,j/2,?_⟩
      calc
        _ = y+2^k*j := e
        _ = y+2^k*(2*(j/2)) := by rw [show 2*(j/2)=j by omega]
        _ = _ := by rw [pow_succ]; ring
    · refine ⟨h+2^k,(j+m)/2,?_⟩
      calc
        _ = (x+m*h)+m*2^k := by ring
        _ = y+2^k*(j+m) := by rw [e]; ring
        _ = y+2^k*(2*((j+m)/2)) := by rw [show 2*((j+m)/2)=j+m by omega]
        _ = _ := by rw [pow_succ]; ring

/-- Retain each chosen letter and its actual positive affine donor. -/
inductive Spells : List (ℕ × ℕ) → ℕ → ℕ → Prop
  | stop (x : ℕ) : Spells [] x x
  | prepend {p : ℕ × ℕ} {w : List (ℕ × ℕ)} {B D x : ℕ} (j : ℕ)
      (buyer : B=p.2+3^20*j) (donor : D=p.1+2^26*j) (tail : Spells w D x) :
      Spells (p::w) B x

theorem Spells.chain {w B x} (path : Spells w B x) (good : ∀ p ∈ w, p ∈ letters) :
    Chain w.length B x := by
  induction path with
  | stop _ => exact Chain.stop _
  | @prepend p w B D x j buyer donor tail ih =>
    exact Chain.prepend ⟨p,good _ (List.mem_cons_self ..),j,buyer,donor⟩
      (ih (fun p hp => good p (List.mem_cons_of_mem _ hp)))

theorem first_residue {p w B x} (path : Spells (p::w) B x) :
    B % 9 = p.2 % 9 := by
  cases path with
  | prepend j buyer _ _ => rw [buyer]; omega

/-- Every word has a canonical congruence on which all lifts have a positive-price path. -/
theorem entire_word (w : List (ℕ × ℕ)) (hw : ∀ p ∈ w,p ∈ letters) :
    ∃ b < (3^20)^w.length, ∀ t : ℕ, ∃ x : ℕ, Spells w (b+(3^20)^w.length*t) x := by
  induction w with
  | nil => exact ⟨0,by decide,fun t => ⟨_,Spells.stop _⟩⟩
  | cons p w ih =>
    have mem : p ∈ letters := hw p (by simp)
    obtain ⟨b,hb,path⟩ := ih (fun z hz => hw z (by simp [hz]))
    let m : ℕ := (3^20)^w.length
    have small : b < m := hb
    obtain ⟨u,hu⟩ := power_odd w.length
    have odd : m%2=1 := by rw [show m=2*u+1 from hu]; omega
    obtain ⟨h,j,e⟩ := meet b p.1 m 26 odd
    let d := p.1+2^26*(j%m)
    have dj : d%m=b := calc
      _ = (p.1+2^26*j)%m := by dsimp [d]; simp [Nat.add_mod,Nat.mul_mod]
      _ = (b+m*h)%m := by rw [e]
      _ = b := by simp [Nat.add_mod,Nat.mod_eq_of_lt small]
    have start : b+m*(d/m)=d := by simpa [dj] using Nat.mod_add_div d m
    have pa := of_decide_eq_true (List.all_eq_true.mp canonical p mem)
    let base := p.2+3^20*(j%m)
    have lower : j%m < m := Nat.mod_lt _ (by omega)
    refine ⟨base,?_,?_⟩
    · change p.2+3^20*(j%m)<(3^20)^(w.length+1)
      calc
        _ < 3^20 + 3^20*(j%m) := Nat.add_lt_add_right pa _
        _ = 3^20*(j%m+1) := by ring
        _ ≤ 3^20*m := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by dsimp [m]; rw [pow_succ]; ring
    · intro t
      obtain ⟨x,hx⟩ := path (d/m+2^26*t)
      refine ⟨x,Spells.prepend (j%m+m*t) ?_ ?_ hx⟩
      · change base+(3^20)^(w.length+1)*t = _
        dsimp [base,m]
        rw [pow_succ]
        ring
      · change b+m*(d/m+2^26*t) = _
        calc
          _ = (b+m*(d/m))+m*(2^26*t) := by ring
          _ = _ := by rw [start]; dsimp [d]; ring

/-- At the Sparse tariff four letters suffice on the original buyer's entire progression. -/
theorem sparse_original (w : List (ℕ × ℕ)) (hw : ∀ p ∈ w,p ∈ letters) (length : w.length=4) :
    ∃ b < (3^20)^4, ∀ t : ℕ, ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) →
      0 < b+(3^20)^4*t → TriplingAgreementBelowWith V P (b+(3^20)^4*t) →
      Q P (b+(3^20)^4*t) := by
  obtain ⟨b,hb,path⟩ := entire_word w hw
  rw [length] at hb path
  refine ⟨b,hb,?_⟩
  intro t P inv pos below
  obtain ⟨x,route⟩ := path t
  have walked := route.chain hw
  rw [length] at walked
  apply interval_buyer (K:=196609) inv walked pos tariffs.1
  intro q pq bound
  have floor (c : ℕ) : c ≤ V c := by unfold V rank; split <;> omega
  exact interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below pq (bound.trans (floor _))

#print axioms entire_word
#print axioms sparse_original
end CollatzConjecture.Row314CrossedWordProgressions
