import Collatz.Community.Ledger.Row314OriginalThreads

namespace CollatzConjecture.Row314Ray40Contacts
open Row314OriginalThreads (Walk)
open Row314CriticalOriginal (old L original_buyer)
open Row314CriticalTransfer (Inv Active Distinct Valid)
open Row314Ray40Price (buyer)
open Row314CommonRank (Below)
open Row314SparseIntersection (Block Member)
open Row314CarrySixShield (direct)
open ThreeLowPairRank (Q)

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096

abbrev X (t : ℕ) := 40125677255+31381059609*t
abbrev W (t : ℕ) := 1486136200+1162261467*t
abbrev thirty (t : ℕ) := 6005282197906+4696546738176*t
abbrev twentyFour (t : ℕ) := 1779342873490+1391569403904*t

theorem left (t : ℕ) : Walk (buyer t) (buyer t) (X t) :=
  Walk.ray (buyer t) 27023769890578 21134460321792 30 40125677255 31381059609
    (by decide +kernel) (by decide +kernel) t

theorem right (t : ℕ) : Walk (buyer t) (9*buyer t-1) (W t) := by
  have a : Walk (buyer t) (thirty t) (9*thirty t-1) :=
    .gate (by unfold thirty; omega) (direct (.ray30 t)) (by unfold thirty buyer; omega)
  have b : Walk (buyer t) (twentyFour t) (9*twentyFour t-1) :=
    .gate (by unfold twentyFour; omega) (direct (.ray24 t)) (by unfold twentyFour buyer; omega)
  have r := Walk.high (buyer t) 27023769890578 21134460321792 30 120377031761 94143178827
    (by decide) (by decide +kernel) (by decide +kernel) t
  have al := Walk.ray (buyer t) 6005282197906 4696546738176 31 361131095294 282429536481
    (by decide +kernel) (by decide +kernel) t
  have ar := Walk.high (buyer t) 6005282197906 4696546738176 31 120377031761 94143178827
    (by decide) (by decide +kernel) (by decide +kernel) t
  have bl := Walk.ray (buyer t) 1779342873490 1391569403904 34 1486136200 1162261467
    (by decide +kernel) (by decide +kernel) t
  have br := Walk.high (buyer t) 1779342873490 1391569403904 34 361131095294 282429536481
    (by decide) (by decide +kernel) (by decide +kernel) t
  exact (((((r.join ar.rev).join a.rev).join al).join br.rev).join b.rev).join bl

theorem equivalent {P : ℕ → Prop} (inv : Inv P) {t} (below : Below old P (buyer t)) :
    Q P (buyer t) ↔ (P (27*W t-145) ↔ P (W t)) := by
  have l := (left t).labels inv (original_buyer t) below
  have r := (right t).labels inv (original_buyer t) below
  unfold Q
  rw [l,r,show 27*W t-145=X t by unfold X W; omega]

theorem numbers (t : ℕ) :
    0<W t ∧ W t<X t ∧ 673*X t < buyer t ∧ 18183*W t < buyer t ∧
    196609*X t<292*buyer t ∧ 196609*W t<11*buyer t := by
  unfold X W buyer
  omega

variable {T : ℕ → ℕ} {t y c m : ℕ}

/-- A single common cut determines which of two size bounds applies. -/
theorem cases_of_block (z : Block old (buyer t) T y c m) :
    let P := Member old (buyer t) T y c m
    (P (X t) ∧ ¬P (W t) ∧ m≤X t ∧ 673*m<buyer t ∧ c<292*buyer t) ∨
    (P (W t) ∧ ¬P (X t) ∧ m≤W t ∧ 18183*m<buyer t ∧ c<11*buyer t) := by
  let P := Member old (buyer t) T y c m
  obtain ⟨inv,low,_,_,bad,_⟩ := z.budgets
  have pay : ¬(P (X t) ↔ P (W t)) := by
    intro hit
    apply bad
    apply (equivalent inv low).mpr
    rw [show 27*W t-145=X t by unfold X W; omega]
    exact hit
  obtain ⟨wp,lt,first,second,fee,small⟩ := numbers t
  have high := z.bounds.2.2.2.1
  by_cases x : P (X t)
  · have le := z.cut.least (X t) (wp.trans lt) x
    exact .inl ⟨x,fun h => pay (iff_of_true x h),le,by omega,by omega⟩
  have w : P (W t) := by
    by_contra h
    exact pay (iff_of_false x h)
  have le := z.cut.least (W t) wp w
  exact .inr ⟨w,x,le,by omega,by omega⟩

theorem bound (z : Block old (buyer t) T y c m) :
    673*m<buyer t ∧ c<292*buyer t ∧ (11*buyer t≤c → Member old (buyer t) T y c m (X t)) := by
  rcases cases_of_block z with ⟨p,_,_,a,b⟩|⟨_,_,_,a,b⟩
  · exact ⟨a,b,fun _ => p⟩
  exact ⟨by omega,by omega,fun h => by omega⟩

theorem pay {P : ℕ → Prop} (inv : Inv P) (sep : Distinct T)
    (escape : ∀ y c m, Block old (buyer t) T y c m → 673*m<buyer t → c<292*buyer t →
      ∃ z, 0<z ∧ z < m ∧ Member old (buyer t) T y c m z)
    (low : Below old P (buyer t)) : Q P (buyer t) := by
  have pos : Valid (buyer t) := by unfold Valid buyer; omega
  apply Row314SparseIntersection.pay inv pos sep _ low
  intro y c m z
  exact escape y c m z (bound z).1 (bound z).2.1

#print axioms equivalent
#print axioms cases_of_block
#print axioms bound
#print axioms pay
end CollatzConjecture.Row314Ray40Contacts
