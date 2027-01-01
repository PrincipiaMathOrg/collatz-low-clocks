import Collatz.Community.Ledger.Row314WidePrice
import Collatz.Community.Ledger.Row314Ray40SmallOdd

namespace CollatzConjecture.Row314ClosePair
open Row314Ray40Contacts (X W twentyFour)
open Row314Ray40Prior (A D J R)
open Row314Ray40Price (buyer)
open Row314CriticalOriginal (old L lp original_buyer)
open Row314CriticalTransfer (Inv Valid Link)
open Row314OriginalThreads (Walk)
open Row314CarrySixShield (direct)
open Row314CommonRank (Below)
open Row314WideRank (Offer)
open OneFamilyChainEndToEnd (label_iterate)
open ThreeLowPairRank (Q)
set_option maxRecDepth 80000
set_option maxHeartbeats 46000000

variable {P : ℕ → Prop} {t d : ℕ} {V : ℕ → ℕ}

abbrev firstD (t : ℕ) := 26390400283+20639121408*t
abbrev nextD (t : ℕ) := 13195200142+10319560704*t
abbrev small (t : ℕ) := 990757463+774840978*t

private theorem run (a d j l s : ℕ) (dv : 2^j ∣ d)
    (check : shortcutStep^[j] a=l ∧ shortcutSlope j a*(d/2^j)=s) (t : ℕ) :
    shortcutStep^[j] (a+d*t)=l+s*t := by
  rw [ForwardSourceReduction.iterate_on_ray dv,check.1,check.2]

private theorem high (a d j l s : ℕ) (pos : 0 < a) (dv : 2^j ∣ 9*d)
    (check : shortcutStep^[j] (9*a-1)=l ∧ shortcutSlope j (9*a-1)*(9*d/2^j)=s) (t : ℕ) :
    shortcutStep^[j] (9*(a+d*t)-1)=l+s*t := by
  rw [show 9*(a+d*t)-1=9*a-1+(9*d)*t by rw [Nat.mul_add,← Nat.mul_assoc]; omega]
  exact run _ _ j _ _ dv check t

theorem relay40 (inv : Inv P) (t : ℕ) :
    (P (9*firstD t-1) ↔ P (X t)) ∧ (P (firstD t) ↔ P (9*nextD t-1)) ∧
      (P (nextD t) ↔ P (small t)) := by
  have a := label_iterate inv 20 (9*firstD t-1)
  have b := label_iterate inv 20 (firstD t)
  have c := label_iterate inv 19 (9*nextD t-1)
  have d := label_iterate inv 19 (nextD t)
  have e := label_iterate inv 1 (small t)
  unfold firstD at a b
  unfold nextD at c d
  unfold small at e
  rw [high 26390400283 20639121408 20 40125677255 31381059609
    (by decide) (by decide +kernel) (by decide +kernel) t] at a
  rw [run 26390400283 20639121408 20 361131095294 282429536481
    (by decide +kernel) (by decide +kernel) t] at b
  rw [high 13195200142 10319560704 19 361131095294 282429536481
    (by decide) (by decide +kernel) (by decide +kernel) t] at c
  rw [run 13195200142 10319560704 19 1486136195 1162261467
    (by decide +kernel) (by decide +kernel) t] at d
  rw [run 990757463 774840978 1 1486136195 1162261467
    (by decide +kernel) (by decide +kernel) t] at e
  exact ⟨a,b.trans c.symm,d.trans e.symm⟩

theorem sizes (t : ℕ) :
    1024*firstD t+786=buyer t ∧ 2*nextD t=firstD t+1 ∧
    Valid (firstD t) ∧ Valid (nextD t) ∧ (firstD t)%72≠10 ∧ (nextD t)%72≠10 ∧
    1239*(22*small t) < buyer t ∧ 2647*(22*J t) < buyer t ∧
    0 < small t ∧ (small t)%3≠0 := by
  unfold Valid firstD nextD small J buyer
  omega

theorem earlier (inv : Inv P) (low : Below old P (buyer t)) :
    P (firstD t) ↔ P (W t) := by
  have a := Walk.ray (buyer t) 26390400283 20639121408 20 361131095294 282429536481
    (by decide +kernel) (by decide +kernel) t
  have b := Walk.high (buyer t) 1779342873490 1391569403904 34 361131095294 282429536481
    (by decide) (by decide +kernel) (by decide +kernel) t
  have g : Walk (buyer t) (twentyFour t) (9*twentyFour t-1) :=
    .gate (by unfold twentyFour; omega) (direct (.ray24 t)) (by unfold twentyFour buyer; omega)
  have c := Walk.ray (buyer t) 1779342873490 1391569403904 34 1486136200 1162261467
    (by decide +kernel) (by decide +kernel) t
  exact (((a.join b.rev).join g.rev).join c).labels inv (original_buyer t) low

theorem both (inv : Inv P) (low : Below old P (buyer t)) :
    (Q P (buyer t) ↔ Q P (firstD t)) ∧
    (Q P (nextD t) ↔ (P (W t-5) ↔ P (W t))) := by
  obtain ⟨p,q,r⟩ := relay40 inv t
  have e := earlier inv low
  have a := label_iterate inv 19 (nextD t)
  unfold nextD at a
  rw [run 13195200142 10319560704 19 1486136195 1162261467
    (by decide +kernel) (by decide +kernel) t] at a
  have l : P (nextD t) ↔ P (W t-5) := by
    rw [show W t-5=1486136195+1162261467*t by unfold W; omega]
    exact a
  refine ⟨?_,iff_congr l (q.symm.trans e)⟩
  obtain ⟨u,v,_,_⟩ := Row314Ray40Prior.contacts inv t
  exact (Row314Ray40Prior.equivalent inv low).trans
    ((iff_congr (u.trans p.symm) (v.trans e.symm)).trans iff_comm)

theorem price (l : Link old (buyer t) V d) : V d ≤ V (firstD t) ∧ V d ≤ V (R t) := by
  obtain ⟨P,inv,low,u,no⟩ := l.separated
  have h := (sizes t).2.2.1
  have f : Valid (R t) := by unfold Valid R; omega
  have eq : Q P (buyer t) ↔ Q P (R t) := Row314Ray40SmallOdd.comparison inv t
  exact ⟨le_of_not_gt (fun lt => no ((both inv low).1.mpr (u _ h.1 h.2 lt))),
    le_of_not_gt (fun lt => no (eq.mpr (u _ f.1 f.2 lt)))⟩

theorem close (inv : Inv P) (low : Below old P (buyer t)) :
    (P (W t) ↔ P 1) ∧ (P (W t-5) ↔ P 1) ∨
      ∃ c, Offer c ∧ 1239*c < buyer t ∧ ¬ Q P c := by
  obtain ⟨_,_,_,_,_,_,l,r,p,u⟩ := sizes t
  obtain ⟨_,_,_,_,_,_,_,j⟩ := Row314Ray40Prior.gaps t
  obtain ⟨_,_,_,m⟩ := Row314Ray40Prior.contacts inv t
  have a := (relay40 inv t).2.2
  have h := (relay40 inv t).2.1
  have k : P (9*nextD t-1) ↔ P (W t) := h.symm.trans (earlier inv low)
  by_cases q : P (J t) ↔ P 1
  · have w := m.symm.trans q
    by_cases y : P (small t) ↔ P 1
    · have yes : Q P (nextD t) := (a.trans y).trans (k.trans w).symm
      exact .inl ⟨w,(((both inv low).2).mp yes).trans w⟩
    obtain ⟨c,o,b,no⟩ := Row314WideRank.request inv p u y
    exact .inr ⟨c,o,by omega,no⟩
  obtain ⟨c,o,b,no⟩ := Row314WideRank.request (z:=J t) inv (by unfold J; omega) j q
  exact .inr ⟨c,o,by omega,no⟩

theorem transfer (inv : Inv P) (low : Below old P (buyer t))
    (all : ∀ c, Offer c → 1239*c < buyer t → Q P c) :
    Q P (nextD t) ∧ (Q P (buyer t) ↔ (P (27*(W t-5)-10) ↔ P 1)) := by
  rcases close inv low with ⟨a,b⟩|⟨c,o,l,no⟩
  · refine ⟨(both inv low).2.mpr (b.trans a.symm),?_⟩
    rw [Row314Ray40Contacts.equivalent inv low, a,
      show 27*(W t-5)-10=27*W t-145 by unfold W; omega]
  exact (no (all c o l)).elim

#print axioms relay40
#print axioms sizes
#print axioms earlier
#print axioms both
#print axioms price
#print axioms close
#print axioms transfer
end CollatzConjecture.Row314ClosePair
