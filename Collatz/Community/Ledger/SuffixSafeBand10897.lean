import Collatz.Community.Ledger.RegistryHistogramComposition
import Collatz.Community.Ledger.SuffixSafeBandDefectWitness
import Collatz.Community.Ledger.SuffixSafeFiniteCore
import Collatz.Community.Ledger.SuffixSafeBandGate

namespace CollatzConjecture.SuffixSafeWallet.Band10897
open BandGate FiniteCore TriplingOneFamilySparseRequests TriplingMersenneSupport RegistryHistogramComposition
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
attribute [local irreducible] paperRequests

private def legal {x y : ℕ} : Walk x y → Bool
  | .nil _ => true
  | .cons (x:=v) d t => legal t && decide (max d.col.price (peak t) < cutoff v)

private theorem legal_iff {x y : ℕ} (p : Walk x y) : legal p=true ↔ p.safe := by
  induction p with
  | nil => simp [legal,Walk.safe]
  | cons d t ih => simp only [legal,Bool.and_eq_true,decide_eq_true_eq,ih,safe_prepend_iff]

private def above {x y : ℕ} (m : ℕ) : Walk x y → Bool
  | .nil x => decide (m < x)
  | .cons (x:=x) _ tail => decide (m < x) && above m tail

private theorem above_iff {x y : ℕ} (m : ℕ) (p : Walk x y) : above m p=true ↔ verticesAbove m p := by
  induction p with
  | nil => simp [above,verticesAbove]
  | cons d t ih => simp only [above,verticesAbove,Bool.and_eq_true,decide_eq_true_eq,ih]

theorem sparse_666730 : TriplingMersenneSupport.S 666730 := by
  let r : RequestRay := ⟨92655,82944,351802,314928⟩
  have inside : r ∈ rowsAt 2 := by decide +kernel
  have mem : r ∈ paperRequests := by
    apply List.mem_of_mem_tail
    rw [physical_tail]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨2,List.mem_range.mpr (by decide),inside⟩)
  have value : parent r 1 = 666730 := by decide
  have found := sparse_of_request (fuel:=Nat.size) (t:=1) mem (by decide) (by decide) (by decide +kernel)
  rw [value] at found
  exact found

theorem sparse_2638993834 : TriplingMersenneSupport.S 2638993834 := by
  let r : RequestRay := ⟨972799,497664,147577258,75497472⟩
  have inside : r ∈ rowsAt 217 := by decide +kernel
  have mem : r ∈ paperRequests := by
    apply List.mem_of_mem_tail
    rw [physical_tail]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨217,List.mem_range.mpr (by decide),inside⟩)
  have value : parent r 33 = 2638993834 := by decide
  have found := sparse_of_request (fuel:=Nat.size) (t:=33) mem (by decide) (by decide) (by decide +kernel)
  rw [value] at found
  exact found

private def smallPart0 : Walk 10897 2587 :=
  (.cons (Dart.forward (.ordinary 10897 (by decide)))
    (.cons (Dart.forward (.ordinary 16346 (by decide)))
    (.cons (Dart.forward (.ordinary 8173 (by decide)))
    (.cons (Dart.forward (.ordinary 12260 (by decide)))
    (.cons (Dart.forward (.ordinary 6130 (by decide)))
    (.cons (Dart.forward (.ordinary 3065 (by decide)))
    (.cons (Dart.forward (.ordinary 4598 (by decide)))
    (.cons (Dart.forward (.ordinary 2299 (by decide)))
    (.cons (Dart.forward (.ordinary 3449 (by decide)))
    (.cons (Dart.forward (.ordinary 5174 (by decide)))
    (Walk.nil 2587)))))))))))

private def smallPart10 : Walk 2587 5528 :=
  (.cons (Dart.forward (.ordinary 2587 (by decide)))
    (.cons (Dart.forward (.ordinary 3881 (by decide)))
    (.cons (Dart.forward (.ordinary 5822 (by decide)))
    (.cons (Dart.forward (.ordinary 2911 (by decide)))
    (.cons (Dart.forward (.ordinary 4367 (by decide)))
    (.cons (Dart.forward (.ordinary 6551 (by decide)))
    (.cons (Dart.forward (.ordinary 9827 (by decide)))
    (.cons (Dart.forward (.ordinary 14741 (by decide)))
    (.cons (Dart.forward (.ordinary 22112 (by decide)))
    (.cons (Dart.forward (.ordinary 11056 (by decide)))
    (Walk.nil 5528)))))))))))

private def smallPart20 : Walk 5528 146 :=
  (.cons (Dart.forward (.ordinary 5528 (by decide)))
    (.cons (Dart.forward (.ordinary 2764 (by decide)))
    (.cons (Dart.forward (.ordinary 1382 (by decide)))
    (.cons (Dart.forward (.ordinary 691 (by decide)))
    (.cons (Dart.forward (.ordinary 1037 (by decide)))
    (.cons (Dart.forward (.ordinary 1556 (by decide)))
    (.cons (Dart.forward (.ordinary 778 (by decide)))
    (.cons (Dart.forward (.ordinary 389 (by decide)))
    (.cons (Dart.forward (.ordinary 584 (by decide)))
    (.cons (Dart.forward (.ordinary 292 (by decide)))
    (Walk.nil 146)))))))))))

private def smallPart30 : Walk 146 28160 :=
  (.cons (Dart.forward (.ordinary 146 (by decide)))
    (.cons (Dart.forward (.ordinary 73 (by decide)))
    (.cons (Dart.backward (.ordinary 220 (by decide)))
    (.cons (Dart.backward (.ordinary 440 (by decide)))
    (.cons (Dart.backward (.ordinary 880 (by decide)))
    (.cons (Dart.backward (.ordinary 1760 (by decide)))
    (.cons (Dart.backward (.ordinary 3520 (by decide)))
    (.cons (Dart.backward (.ordinary 7040 (by decide)))
    (.cons (Dart.backward (.ordinary 14080 (by decide)))
    (.cons (Dart.backward (.ordinary 28160 (by decide)))
    (Walk.nil 28160)))))))))))

private def smallPart40 : Walk 28160 355991 :=
  (.cons (Dart.backward (.ordinary 18773 (by decide)))
    (.cons (Dart.backward (.ordinary 37546 (by decide)))
    (.cons (Dart.backward (.ordinary 75092 (by decide)))
    (.cons (Dart.backward (.ordinary 150184 (by decide)))
    (.cons (Dart.backward (.ordinary 300368 (by decide)))
    (.cons (Dart.backward (.ordinary 600736 (by decide)))
    (.cons (Dart.backward (.ordinary 1201472 (by decide)))
    (.cons (Dart.backward (.ordinary 800981 (by decide)))
    (.cons (Dart.backward (.ordinary 533987 (by decide)))
    (.cons (Dart.backward (.ordinary 355991 (by decide)))
    (Walk.nil 355991)))))))))))

private def smallPart50 : Walk 355991 4500427 :=
  (.cons (Dart.backward (.ordinary 711982 (by decide)))
    (.cons (Dart.backward (.ordinary 1423964 (by decide)))
    (.cons (Dart.backward (.ordinary 949309 (by decide)))
    (.cons (Dart.backward (.ordinary 1898618 (by decide)))
    (.cons (Dart.backward (.ordinary 3797236 (by decide)))
    (.cons (Dart.backward (.ordinary 7594472 (by decide)))
    (.cons (Dart.backward (.ordinary 5062981 (by decide)))
    (.cons (Dart.backward (.ordinary 10125962 (by decide)))
    (.cons (Dart.backward (.ordinary 6750641 (by decide)))
    (.cons (Dart.backward (.ordinary 4500427 (by decide)))
    (Walk.nil 4500427)))))))))))

private def smallPart60 : Walk 4500427 46880 :=
  (.cons (Dart.backward (.ordinary 9000854 (by decide)))
    (.cons (Dart.backward (.ordinary 6000569 (by decide)))
    (.cons (Dart.backward (.gate 666730 (by decide) sparse_666730))
    (.cons (Dart.forward (.ordinary 666730 (by decide)))
    (.cons (Dart.forward (.ordinary 333365 (by decide)))
    (.cons (Dart.forward (.ordinary 500048 (by decide)))
    (.cons (Dart.forward (.ordinary 250024 (by decide)))
    (.cons (Dart.forward (.ordinary 125012 (by decide)))
    (.cons (Dart.forward (.ordinary 62506 (by decide)))
    (.cons (Dart.forward (.ordinary 31253 (by decide)))
    (Walk.nil 46880)))))))))))

private def smallPart70 : Walk 46880 1237 :=
  (.cons (Dart.forward (.ordinary 46880 (by decide)))
    (.cons (Dart.forward (.ordinary 23440 (by decide)))
    (.cons (Dart.forward (.ordinary 11720 (by decide)))
    (.cons (Dart.forward (.ordinary 5860 (by decide)))
    (.cons (Dart.forward (.ordinary 2930 (by decide)))
    (.cons (Dart.forward (.ordinary 1465 (by decide)))
    (.cons (Dart.forward (.ordinary 2198 (by decide)))
    (.cons (Dart.forward (.ordinary 1099 (by decide)))
    (.cons (Dart.forward (.ordinary 1649 (by decide)))
    (.cons (Dart.forward (.ordinary 2474 (by decide)))
    (Walk.nil 1237)))))))))))

private def smallPart80 : Walk 1237 11 :=
  (.cons (Dart.forward (.ordinary 1237 (by decide)))
    (.cons (Dart.forward (.ordinary 1856 (by decide)))
    (.cons (Dart.forward (.ordinary 928 (by decide)))
    (.cons (Dart.forward (.ordinary 464 (by decide)))
    (.cons (Dart.forward (.ordinary 232 (by decide)))
    (.cons (Dart.forward (.ordinary 116 (by decide)))
    (.cons (Dart.forward (.ordinary 58 (by decide)))
    (.cons (Dart.forward (.ordinary 29 (by decide)))
    (.cons (Dart.forward (.ordinary 44 (by decide)))
    (.cons (Dart.forward (.ordinary 22 (by decide)))
    (Walk.nil 11)))))))))))

private def smallPart90 : Walk 11 1 :=
  (.cons (Dart.forward (.ordinary 11 (by decide)))
    (.cons (Dart.forward (.ordinary 17 (by decide)))
    (.cons (Dart.forward (.ordinary 26 (by decide)))
    (.cons (Dart.forward (.ordinary 13 (by decide)))
    (.cons (Dart.forward (.ordinary 20 (by decide)))
    (.cons (Dart.forward (.ordinary 10 (by decide)))
    (.cons (Dart.forward (.ordinary 5 (by decide)))
    (.cons (Dart.forward (.ordinary 8 (by decide)))
    (.cons (Dart.forward (.ordinary 4 (by decide)))
    (.cons (Dart.forward (.ordinary 2 (by decide)))
    (Walk.nil 1)))))))))))

private def small : Walk 10897 1 := (join smallPart0 (join smallPart10 (join smallPart20 (join smallPart30 (join smallPart40 (join smallPart50 (join smallPart60 (join smallPart70 (join smallPart80 smallPart90)))))))))

private def entryPart0 : Walk 21794 2479648 :=
  (.cons (Dart.backward (.ordinary 43588 (by decide)))
    (.cons (Dart.backward (.ordinary 87176 (by decide)))
    (.cons (Dart.backward (.ordinary 58117 (by decide)))
    (.cons (Dart.backward (.ordinary 116234 (by decide)))
    (.cons (Dart.backward (.ordinary 77489 (by decide)))
    (.cons (Dart.backward (.ordinary 154978 (by decide)))
    (.cons (Dart.backward (.ordinary 309956 (by decide)))
    (.cons (Dart.backward (.ordinary 619912 (by decide)))
    (.cons (Dart.backward (.ordinary 1239824 (by decide)))
    (.cons (Dart.backward (.ordinary 2479648 (by decide)))
    (Walk.nil 2479648)))))))))))

private def entryPart10 : Walk 2479648 31347637 :=
  (.cons (Dart.backward (.ordinary 4959296 (by decide)))
    (.cons (Dart.backward (.ordinary 3306197 (by decide)))
    (.cons (Dart.backward (.ordinary 2204131 (by decide)))
    (.cons (Dart.backward (.ordinary 4408262 (by decide)))
    (.cons (Dart.backward (.ordinary 2938841 (by decide)))
    (.cons (Dart.backward (.ordinary 5877682 (by decide)))
    (.cons (Dart.backward (.ordinary 11755364 (by decide)))
    (.cons (Dart.backward (.ordinary 23510728 (by decide)))
    (.cons (Dart.backward (.ordinary 47021456 (by decide)))
    (.cons (Dart.backward (.ordinary 31347637 (by decide)))
    (Walk.nil 31347637)))))))))))

private def entryPart20 : Walk 31347637 132098683 :=
  (.cons (Dart.backward (.ordinary 62695274 (by decide)))
    (.cons (Dart.backward (.ordinary 125390548 (by decide)))
    (.cons (Dart.backward (.ordinary 250781096 (by decide)))
    (.cons (Dart.backward (.ordinary 167187397 (by decide)))
    (.cons (Dart.backward (.ordinary 334374794 (by decide)))
    (.cons (Dart.backward (.ordinary 222916529 (by decide)))
    (.cons (Dart.backward (.ordinary 148611019 (by decide)))
    (.cons (Dart.backward (.ordinary 297222038 (by decide)))
    (.cons (Dart.backward (.ordinary 198148025 (by decide)))
    (.cons (Dart.backward (.ordinary 132098683 (by decide)))
    (Walk.nil 132098683)))))))))))

private def entryPart30 : Walk 132098683 45089683712 :=
  (.cons (Dart.backward (.ordinary 264197366 (by decide)))
    (.cons (Dart.backward (.ordinary 176131577 (by decide)))
    (.cons (Dart.backward (.ordinary 352263154 (by decide)))
    (.cons (Dart.backward (.ordinary 704526308 (by decide)))
    (.cons (Dart.backward (.ordinary 1409052616 (by decide)))
    (.cons (Dart.backward (.ordinary 2818105232 (by decide)))
    (.cons (Dart.backward (.ordinary 5636210464 (by decide)))
    (.cons (Dart.backward (.ordinary 11272420928 (by decide)))
    (.cons (Dart.backward (.ordinary 22544841856 (by decide)))
    (.cons (Dart.backward (.ordinary 45089683712 (by decide)))
    (Walk.nil 45089683712)))))))))))

private def entryPart40 : Walk 45089683712 23750944505 :=
  (.cons (Dart.backward (.ordinary 30059789141 (by decide)))
    (.cons (Dart.backward (.ordinary 20039859427 (by decide)))
    (.cons (Dart.backward (.ordinary 40079718854 (by decide)))
    (.cons (Dart.backward (.ordinary 26719812569 (by decide)))
    (.cons (Dart.backward (.ordinary 17813208379 (by decide)))
    (.cons (Dart.backward (.ordinary 35626416758 (by decide)))
    (.cons (Dart.backward (.ordinary 23750944505 (by decide)))
    (Walk.nil 23750944505))))))))

private def entry : Walk 21794 23750944505 := (join entryPart0 (join entryPart10 (join entryPart20 (join entryPart30 entryPart40))))

private def exitPathPart0 : Walk 2638993834 23194282 :=
  (.cons (Dart.forward (.ordinary 2638993834 (by decide)))
    (.cons (Dart.forward (.ordinary 1319496917 (by decide)))
    (.cons (Dart.forward (.ordinary 1979245376 (by decide)))
    (.cons (Dart.forward (.ordinary 989622688 (by decide)))
    (.cons (Dart.forward (.ordinary 494811344 (by decide)))
    (.cons (Dart.forward (.ordinary 247405672 (by decide)))
    (.cons (Dart.forward (.ordinary 123702836 (by decide)))
    (.cons (Dart.forward (.ordinary 61851418 (by decide)))
    (.cons (Dart.forward (.ordinary 30925709 (by decide)))
    (.cons (Dart.forward (.ordinary 46388564 (by decide)))
    (Walk.nil 23194282)))))))))))

private def exitPathPart10 : Walk 23194282 67952 :=
  (.cons (Dart.forward (.ordinary 23194282 (by decide)))
    (.cons (Dart.forward (.ordinary 11597141 (by decide)))
    (.cons (Dart.forward (.ordinary 17395712 (by decide)))
    (.cons (Dart.forward (.ordinary 8697856 (by decide)))
    (.cons (Dart.forward (.ordinary 4348928 (by decide)))
    (.cons (Dart.forward (.ordinary 2174464 (by decide)))
    (.cons (Dart.forward (.ordinary 1087232 (by decide)))
    (.cons (Dart.forward (.ordinary 543616 (by decide)))
    (.cons (Dart.forward (.ordinary 271808 (by decide)))
    (.cons (Dart.forward (.ordinary 135904 (by decide)))
    (Walk.nil 67952)))))))))))

private def exitPathPart20 : Walk 67952 1792 :=
  (.cons (Dart.forward (.ordinary 67952 (by decide)))
    (.cons (Dart.forward (.ordinary 33976 (by decide)))
    (.cons (Dart.forward (.ordinary 16988 (by decide)))
    (.cons (Dart.forward (.ordinary 8494 (by decide)))
    (.cons (Dart.forward (.ordinary 4247 (by decide)))
    (.cons (Dart.forward (.ordinary 6371 (by decide)))
    (.cons (Dart.forward (.ordinary 9557 (by decide)))
    (.cons (Dart.forward (.ordinary 14336 (by decide)))
    (.cons (Dart.forward (.ordinary 7168 (by decide)))
    (.cons (Dart.forward (.ordinary 3584 (by decide)))
    (Walk.nil 1792)))))))))))

private def exitPathPart30 : Walk 1792 17 :=
  (.cons (Dart.forward (.ordinary 1792 (by decide)))
    (.cons (Dart.forward (.ordinary 896 (by decide)))
    (.cons (Dart.forward (.ordinary 448 (by decide)))
    (.cons (Dart.forward (.ordinary 224 (by decide)))
    (.cons (Dart.forward (.ordinary 112 (by decide)))
    (.cons (Dart.forward (.ordinary 56 (by decide)))
    (.cons (Dart.forward (.ordinary 28 (by decide)))
    (.cons (Dart.forward (.ordinary 14 (by decide)))
    (.cons (Dart.forward (.ordinary 7 (by decide)))
    (.cons (Dart.forward (.ordinary 11 (by decide)))
    (Walk.nil 17)))))))))))

private def exitPathPart40 : Walk 17 1 :=
  (.cons (Dart.forward (.ordinary 17 (by decide)))
    (.cons (Dart.forward (.ordinary 26 (by decide)))
    (.cons (Dart.forward (.ordinary 13 (by decide)))
    (.cons (Dart.forward (.ordinary 20 (by decide)))
    (.cons (Dart.forward (.ordinary 10 (by decide)))
    (.cons (Dart.forward (.ordinary 5 (by decide)))
    (.cons (Dart.forward (.ordinary 8 (by decide)))
    (.cons (Dart.forward (.ordinary 4 (by decide)))
    (.cons (Dart.forward (.ordinary 2 (by decide)))
    (Walk.nil 1))))))))))

private def exitPath : Walk 2638993834 1 := (join exitPathPart0 (join exitPathPart10 (join exitPathPart20 (join exitPathPart30 exitPathPart40))))

private def large : Walk 21794 1 := join entry (.cons (Dart.backward (.gate 2638993834 (by decide) sparse_2638993834)) exitPath)

private def capPart0 : Walk 21794 5174 :=
  (.cons (Dart.forward (.ordinary 21794 (by decide)))
    (.cons (Dart.forward (.ordinary 10897 (by decide)))
    (.cons (Dart.forward (.ordinary 16346 (by decide)))
    (.cons (Dart.forward (.ordinary 8173 (by decide)))
    (.cons (Dart.forward (.ordinary 12260 (by decide)))
    (.cons (Dart.forward (.ordinary 6130 (by decide)))
    (.cons (Dart.forward (.ordinary 3065 (by decide)))
    (.cons (Dart.forward (.ordinary 4598 (by decide)))
    (.cons (Dart.forward (.ordinary 2299 (by decide)))
    (.cons (Dart.forward (.ordinary 3449 (by decide)))
    (Walk.nil 5174)))))))))))

private def capPart10 : Walk 5174 11056 :=
  (.cons (Dart.forward (.ordinary 5174 (by decide)))
    (.cons (Dart.forward (.ordinary 2587 (by decide)))
    (.cons (Dart.forward (.ordinary 3881 (by decide)))
    (.cons (Dart.forward (.ordinary 5822 (by decide)))
    (.cons (Dart.forward (.ordinary 2911 (by decide)))
    (.cons (Dart.forward (.ordinary 4367 (by decide)))
    (.cons (Dart.forward (.ordinary 6551 (by decide)))
    (.cons (Dart.forward (.ordinary 9827 (by decide)))
    (.cons (Dart.forward (.ordinary 14741 (by decide)))
    (.cons (Dart.forward (.ordinary 22112 (by decide)))
    (Walk.nil 11056)))))))))))

private def capPart20 : Walk 11056 292 :=
  (.cons (Dart.forward (.ordinary 11056 (by decide)))
    (.cons (Dart.forward (.ordinary 5528 (by decide)))
    (.cons (Dart.forward (.ordinary 2764 (by decide)))
    (.cons (Dart.forward (.ordinary 1382 (by decide)))
    (.cons (Dart.forward (.ordinary 691 (by decide)))
    (.cons (Dart.forward (.ordinary 1037 (by decide)))
    (.cons (Dart.forward (.ordinary 1556 (by decide)))
    (.cons (Dart.forward (.ordinary 778 (by decide)))
    (.cons (Dart.forward (.ordinary 389 (by decide)))
    (.cons (Dart.forward (.ordinary 584 (by decide)))
    (Walk.nil 292)))))))))))

private def capPart30 : Walk 292 14080 :=
  (.cons (Dart.forward (.ordinary 292 (by decide)))
    (.cons (Dart.forward (.ordinary 146 (by decide)))
    (.cons (Dart.forward (.ordinary 73 (by decide)))
    (.cons (Dart.backward (.ordinary 220 (by decide)))
    (.cons (Dart.backward (.ordinary 440 (by decide)))
    (.cons (Dart.backward (.ordinary 880 (by decide)))
    (.cons (Dart.backward (.ordinary 1760 (by decide)))
    (.cons (Dart.backward (.ordinary 3520 (by decide)))
    (.cons (Dart.backward (.ordinary 7040 (by decide)))
    (.cons (Dart.backward (.ordinary 14080 (by decide)))
    (Walk.nil 14080)))))))))))

private def capPart40 : Walk 14080 533987 :=
  (.cons (Dart.backward (.ordinary 28160 (by decide)))
    (.cons (Dart.backward (.ordinary 18773 (by decide)))
    (.cons (Dart.backward (.ordinary 37546 (by decide)))
    (.cons (Dart.backward (.ordinary 75092 (by decide)))
    (.cons (Dart.backward (.ordinary 150184 (by decide)))
    (.cons (Dart.backward (.ordinary 300368 (by decide)))
    (.cons (Dart.backward (.ordinary 600736 (by decide)))
    (.cons (Dart.backward (.ordinary 1201472 (by decide)))
    (.cons (Dart.backward (.ordinary 800981 (by decide)))
    (.cons (Dart.backward (.ordinary 533987 (by decide)))
    (Walk.nil 533987)))))))))))

private def capPart50 : Walk 533987 6750641 :=
  (.cons (Dart.backward (.ordinary 355991 (by decide)))
    (.cons (Dart.backward (.ordinary 711982 (by decide)))
    (.cons (Dart.backward (.ordinary 1423964 (by decide)))
    (.cons (Dart.backward (.ordinary 949309 (by decide)))
    (.cons (Dart.backward (.ordinary 1898618 (by decide)))
    (.cons (Dart.backward (.ordinary 3797236 (by decide)))
    (.cons (Dart.backward (.ordinary 7594472 (by decide)))
    (.cons (Dart.backward (.ordinary 5062981 (by decide)))
    (.cons (Dart.backward (.ordinary 10125962 (by decide)))
    (.cons (Dart.backward (.ordinary 6750641 (by decide)))
    (Walk.nil 6750641)))))))))))

private def capPart60 : Walk 6750641 31253 :=
  (.cons (Dart.backward (.ordinary 4500427 (by decide)))
    (.cons (Dart.backward (.ordinary 9000854 (by decide)))
    (.cons (Dart.backward (.ordinary 6000569 (by decide)))
    (.cons (Dart.backward (.gate 666730 (by decide) sparse_666730))
    (.cons (Dart.forward (.ordinary 666730 (by decide)))
    (.cons (Dart.forward (.ordinary 333365 (by decide)))
    (.cons (Dart.forward (.ordinary 500048 (by decide)))
    (.cons (Dart.forward (.ordinary 250024 (by decide)))
    (.cons (Dart.forward (.ordinary 125012 (by decide)))
    (.cons (Dart.forward (.ordinary 62506 (by decide)))
    (Walk.nil 31253)))))))))))

private def capPart70 : Walk 31253 2474 :=
  (.cons (Dart.forward (.ordinary 31253 (by decide)))
    (.cons (Dart.forward (.ordinary 46880 (by decide)))
    (.cons (Dart.forward (.ordinary 23440 (by decide)))
    (.cons (Dart.forward (.ordinary 11720 (by decide)))
    (.cons (Dart.forward (.ordinary 5860 (by decide)))
    (.cons (Dart.forward (.ordinary 2930 (by decide)))
    (.cons (Dart.forward (.ordinary 1465 (by decide)))
    (.cons (Dart.forward (.ordinary 2198 (by decide)))
    (.cons (Dart.forward (.ordinary 1099 (by decide)))
    (.cons (Dart.forward (.ordinary 1649 (by decide)))
    (Walk.nil 2474)))))))))))

private def capPart80 : Walk 2474 22 :=
  (.cons (Dart.forward (.ordinary 2474 (by decide)))
    (.cons (Dart.forward (.ordinary 1237 (by decide)))
    (.cons (Dart.forward (.ordinary 1856 (by decide)))
    (.cons (Dart.forward (.ordinary 928 (by decide)))
    (.cons (Dart.forward (.ordinary 464 (by decide)))
    (.cons (Dart.forward (.ordinary 232 (by decide)))
    (.cons (Dart.forward (.ordinary 116 (by decide)))
    (.cons (Dart.forward (.ordinary 58 (by decide)))
    (.cons (Dart.forward (.ordinary 29 (by decide)))
    (.cons (Dart.forward (.ordinary 44 (by decide)))
    (Walk.nil 22)))))))))))

private def capPart90 : Walk 22 2 :=
  (.cons (Dart.forward (.ordinary 22 (by decide)))
    (.cons (Dart.forward (.ordinary 11 (by decide)))
    (.cons (Dart.forward (.ordinary 17 (by decide)))
    (.cons (Dart.forward (.ordinary 26 (by decide)))
    (.cons (Dart.forward (.ordinary 13 (by decide)))
    (.cons (Dart.forward (.ordinary 20 (by decide)))
    (.cons (Dart.forward (.ordinary 10 (by decide)))
    (.cons (Dart.forward (.ordinary 5 (by decide)))
    (.cons (Dart.forward (.ordinary 8 (by decide)))
    (.cons (Dart.forward (.ordinary 4 (by decide)))
    (Walk.nil 2)))))))))))

private def capPart100 : Walk 2 1 :=
  (.cons (Dart.forward (.ordinary 2 (by decide)))
    (Walk.nil 1))

private def cap : Walk 21794 1 := (join capPart0 (join capPart10 (join capPart20 (join capPart30 (join capPart40 (join capPart50 (join capPart60 (join capPart70 (join capPart80 (join capPart90 capPart100))))))))))

theorem smaller_walk : ∃ p : Walk 10897 1, p.length=100 ∧ p.safe ∧ peak p=666730 := by
  exact ⟨small,by decide +kernel,(legal_iff _).mp (by decide +kernel),by decide +kernel⟩

theorem band_walk : ∃ p : Walk 21794 1, p.length=97 ∧ p.safe ∧ peak p=2638993834 := by
  exact ⟨large,by decide +kernel,(legal_iff _).mp (by decide +kernel),by decide +kernel⟩

theorem restricted_walk : ∃ p : Walk 21794 1, p.length=101 ∧ p.safe ∧ p.allBelow (cutoff 10897) := by
  exact ⟨cap,by decide +kernel,(legal_iff _).mp (by decide +kernel),
    (allBelow_iff_peak _ (by decide)).mpr (by decide +kernel)⟩

/-- The first 47 ordinary darts reach the upper endpoint of the expensive band gate. -/
theorem band_entry : cutoff 10897 ≤ 2638993834 ∧ 2638993834 < cutoff 21794 ∧
    ∃ p : Walk 21794 23750944505, p.length=47 ∧ p.safe ∧ p.allBelow (cutoff 10897) ∧
      verticesAbove 10897 p := by
  exact ⟨by decide,by decide,entry,by decide +kernel,(legal_iff _).mp (by decide +kernel),
    (allBelow_iff_peak _ (by decide)).mpr (by decide +kernel),
    (above_iff _ _).mp (by decide +kernel)⟩

theorem bounds (R : Reachability) : distance R 10897 ≤ 100 ∧ distance R 21794 ≤ 97 := by
  obtain ⟨p,hp,hs,_⟩ := smaller_walk
  obtain ⟨q,hq,ht,_⟩ := band_walk
  exact ⟨hp ▸ distance_le R (by decide) p hs, hq ▸ distance_le R (by decide) q ht⟩

end CollatzConjecture.SuffixSafeWallet.Band10897
