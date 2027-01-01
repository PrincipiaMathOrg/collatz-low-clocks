import Collatz.Community.Ledger.Row314Exact31ChargeBuyer

namespace CollatzConjecture.Row314Exact31PriceDispatch
open Row314Exact31ChargeBuyer (source original_of_witness)
open Row314Exact31ThirdCharge (buyer lower upper read_address port_contact)
open Row314Exact62FourReadings (four)
open Row314RunOneSourceOriginal (stock)
open Row314RunOneSourceOriginalClient (Witness)
open Row314SmallerTransfers (Meets)

inductive Move where
  | direct
  | contracted
  | expanded

def receive (move : Move) (x : ℕ) : ℕ :=
  match move with
  | .direct => x
  | .contracted => (x+1)/3-1
  | .expanded => 3*(x+1)-1

def compatible (move : Move) (positive : Bool) : Prop :=
  match move with
  | .direct => True
  | .contracted => positive=false
  | .expanded => positive=true

noncomputable def positive (x : ℕ) : Bool := by
  classical
  exact decide (four (x+1))

private theorem port {x : ℕ} (three : 3∣x+1) (m : Move) (fits : compatible m (positive x)) :
    Meets x (receive m x) := by
  classical
  cases m with
  | direct => exact ⟨0,0,rfl⟩
  | contracted =>
    apply (port_contact x three).2
    simpa [compatible,positive] using fits
  | expanded =>
    apply (port_contact x three).1
    simpa [compatible,positive] using fits

private theorem chain {x y z : ℕ} (a : Meets x y) (b : Meets y z) : Meets x z := by
  obtain ⟨i,j,left⟩ := a
  obtain ⟨u,v,right⟩ := b
  exact ⟨u+i,j+v,calc
    shortcutStep^[u+i] x = shortcutStep^[u+j] y := by
      rw [Function.iterate_add_apply,Function.iterate_add_apply,left]
    _ = shortcutStep^[j+u] y := by rw [Nat.add_comm u j]
    _ = shortcutStep^[j+v] z := by
      rw [Function.iterate_add_apply,Function.iterate_add_apply,right]⟩

private theorem clocks (t : ℕ) : Meets (source t) (lower t) ∧ Meets (9*source t-1) (upper t) := by
  constructor
  · refine ⟨43,0,?_⟩
    change shortcutStep^[43] (source t) = lower t
    exact Row314AffineWordReplay.sound 43 _ _ _ _ (by decide +kernel) t
  · refine ⟨43,0,?_⟩
    change shortcutStep^[43] (9*source t-1) = upper t
    rw [show 9*source t-1 = 3280913442188787905+4674604471815241728*t by unfold source; omega]
    exact Row314AffineWordReplay.sound 43 _ _ _ _ (by decide +kernel) t

/-- A positive donor with one original wallet and its two recorded contacts. -/
def Chart (t : ℕ) (lo hi : Move) : Prop :=
  ∃ d : ℕ, 0<d ∧ d%9=1 ∧ stock d<2^65*source t ∧
    ((Meets (receive lo (lower t)) d ∧ Meets (receive hi (upper t)) (9*d-1)) ∨
     (Meets (receive lo (lower t)) (9*d-1) ∧ Meets (receive hi (upper t)) d))

theorem witness {t : ℕ} {lo hi : Move} (chart : Chart t lo hi)
    (l : compatible lo (positive (lower t))) (h : compatible hi (positive (upper t))) :
    Witness (source t) := by
  obtain ⟨d,p,unit,lt,paths⟩ := chart
  obtain ⟨sl,su⟩ := clocks t
  obtain ⟨tl,tu⟩ := Row314Exact31ThirdCharge.port_divisibility t
  have a := chain sl (port tl lo l)
  have b := chain su (port tu hi h)
  refine ⟨d,p,unit,lt,?_⟩
  rcases paths with ⟨x,y⟩ | ⟨x,y⟩
  · exact Or.inl ⟨chain a x,chain b y⟩
  · exact Or.inr ⟨chain a x,chain b y⟩

abbrev Reading (r k t : ℕ) :=
  Row314CofactorCharge.reading 4036138705162619529490 39 21 r 0 k (buyer t)

/-- At every leaf the chosen original donor certifies the whole natural progression. -/
def Leaf (r k : ℕ) : Prop :=
  ∀ a b : Bool, ∃ lo hi : Move, compatible lo a ∧ compatible hi b ∧
    ∀ j : ℕ, Chart (r+3^k*j) lo hi

inductive Cover : ℕ → ℕ → Prop where
  | leaf {r k} : Leaf r k → Cover r k
  | fork {r k} : Cover r (k+1) → Cover (r+3^k) (k+1) → Cover (r+2*3^k) (k+1) → Cover r k

theorem children {r k t : ℕ} (gate : Reading r k t) :
    Reading r (k+1) t ∨ Reading (r+3^k) (k+1) t ∨ Reading (r+2*3^k) (k+1) t := by
  obtain ⟨j,addr⟩ := (read_address t r k).mp gate
  let n := j/3
  have split : j=3*n ∨ j=3*n+1 ∨ j=3*n+2 := by dsimp [n]; omega
  rcases split with z | z | z
  · apply Or.inl
    apply (read_address _ _ _).mpr
    exact ⟨n,by rw [addr,z,pow_succ]; ring⟩
  · apply Or.inr; apply Or.inl
    apply (read_address _ _ _).mpr
    exact ⟨n,by rw [addr,z,pow_succ]; ring⟩
  · apply Or.inr; apply Or.inr
    apply (read_address _ _ _).mpr
    exact ⟨n,by rw [addr,z,pow_succ]; ring⟩

theorem funded {r k : ℕ} (proof : Cover r k) {t : ℕ} (gate : Reading r k t) :
    Witness (source t) := by
  induction proof with
  | @leaf r k leaf =>
    obtain ⟨j,addr⟩ := (read_address t r k).mp gate
    obtain ⟨lo,hi,l,h,chart⟩ := leaf (positive (lower t)) (positive (upper t))
    exact witness (addr.symm ▸ chart j) l h
  | fork _ _ _ first second third =>
    rcases children gate with h | h | h
    · exact first h
    · exact second h
    · exact third h

theorem original {r k t : ℕ} (covered : Cover r k) (gate : Reading r k t)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer t)) :
    ThreeLowPairRank.Q P (buyer t) :=
  original_of_witness t (funded covered gate) inv prior

#print axioms children
#print axioms witness
#print axioms original
end CollatzConjecture.Row314Exact31PriceDispatch
