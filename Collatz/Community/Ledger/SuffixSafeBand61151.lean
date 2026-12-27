import Collatz.Community.Ledger.SuffixSafeBand10897
import Collatz.Community.Ledger.RegistryHistogramComposition
import Collatz.Community.Ledger.SuffixSafeBandDefectWitness
import Collatz.Community.Ledger.TriplingSparseRowZero
import Collatz.Community.Ledger.SuffixSafeFiniteCore
import Collatz.Community.Ledger.SuffixSafeBandGate

namespace CollatzConjecture.SuffixSafeWallet.Band61151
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

theorem sparse_16887945898 : TriplingMersenneSupport.S 16887945898 := by
  let r : RequestRay := ⟨147951,82944,561754,314928⟩
  have inside : r ∈ rowsAt 2 := by decide +kernel
  have mem : r ∈ paperRequests := by
    apply List.mem_of_mem_tail
    rw [physical_tail]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨2,List.mem_range.mpr (by decide),inside⟩)
  have value : parent r 53623 = 16887945898 := by decide
  have found := sparse_of_request (fuel:=Nat.size) (t:=53623) mem (by decide) (by decide) (by decide +kernel)
  rw [value] at found
  exact found

theorem sparse_133737130 : TriplingMersenneSupport.S 133737130 := by
  let r : RequestRay := ⟨882687,497664,2353834,1327104⟩
  have inside : r ∈ rowsAt 193 := by decide +kernel
  have mem : r ∈ paperRequests := by
    apply List.mem_of_mem_tail
    rw [physical_tail]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨193,List.mem_range.mpr (by decide),inside⟩)
  have value : parent r 99 = 133737130 := by decide
  have found := sparse_of_request (fuel:=Nat.size) (t:=99) mem (by decide) (by decide) (by decide +kernel)
  rw [value] at found
  exact found

theorem sparse_337816234 : TriplingMersenneSupport.S 337816234 :=
  TriplingMersenneSupport.sparse_of_row_zero _ (by decide) (by decide) (by decide +kernel)

private def entryPart0 : Walk 122302 4638413 :=
  (.cons (Dart.backward (.ordinary 244604 (by decide)))
    (.cons (Dart.backward (.ordinary 489208 (by decide)))
    (.cons (Dart.backward (.ordinary 978416 (by decide)))
    (.cons (Dart.backward (.ordinary 652277 (by decide)))
    (.cons (Dart.backward (.ordinary 1304554 (by decide)))
    (.cons (Dart.backward (.ordinary 2609108 (by decide)))
    (.cons (Dart.backward (.ordinary 1739405 (by decide)))
    (.cons (Dart.backward (.ordinary 3478810 (by decide)))
    (.cons (Dart.backward (.ordinary 6957620 (by decide)))
    (.cons (Dart.backward (.ordinary 4638413 (by decide)))
    (Walk.nil 4638413)))))))))))

private def entryPart10 : Walk 4638413 1583244928 :=
  (.cons (Dart.backward (.ordinary 9276826 (by decide)))
    (.cons (Dart.backward (.ordinary 18553652 (by decide)))
    (.cons (Dart.backward (.ordinary 12369101 (by decide)))
    (.cons (Dart.backward (.ordinary 24738202 (by decide)))
    (.cons (Dart.backward (.ordinary 49476404 (by decide)))
    (.cons (Dart.backward (.ordinary 98952808 (by decide)))
    (.cons (Dart.backward (.ordinary 197905616 (by decide)))
    (.cons (Dart.backward (.ordinary 395811232 (by decide)))
    (.cons (Dart.backward (.ordinary 791622464 (by decide)))
    (.cons (Dart.backward (.ordinary 1583244928 (by decide)))
    (Walk.nil 1583244928)))))))))))

private def entryPart20 : Walk 1583244928 16887945898 :=
  (.cons (Dart.backward (.ordinary 3166489856 (by decide)))
    (.cons (Dart.backward (.ordinary 6332979712 (by decide)))
    (.cons (Dart.backward (.ordinary 12665959424 (by decide)))
    (.cons (Dart.backward (.ordinary 8443972949 (by decide)))
    (.cons (Dart.backward (.ordinary 16887945898 (by decide)))
    (Walk.nil 16887945898))))))

private def entry : Walk 122302 16887945898 := (join entryPart0 (join entryPart10 entryPart20))

private def betweenPart0 : Walk 151991513081 324614686634 :=
  (.cons (Dart.forward (.ordinary 151991513081 (by decide)))
    (.cons (Dart.forward (.ordinary 227987269622 (by decide)))
    (.cons (Dart.forward (.ordinary 113993634811 (by decide)))
    (.cons (Dart.forward (.ordinary 170990452217 (by decide)))
    (.cons (Dart.forward (.ordinary 256485678326 (by decide)))
    (.cons (Dart.forward (.ordinary 128242839163 (by decide)))
    (.cons (Dart.forward (.ordinary 192364258745 (by decide)))
    (.cons (Dart.forward (.ordinary 288546388118 (by decide)))
    (.cons (Dart.forward (.ordinary 144273194059 (by decide)))
    (.cons (Dart.forward (.ordinary 216409791089 (by decide)))
    (Walk.nil 324614686634)))))))))))

private def betweenPart10 : Walk 324614686634 8559176309 :=
  (.cons (Dart.forward (.ordinary 324614686634 (by decide)))
    (.cons (Dart.forward (.ordinary 162307343317 (by decide)))
    (.cons (Dart.forward (.ordinary 243461014976 (by decide)))
    (.cons (Dart.forward (.ordinary 121730507488 (by decide)))
    (.cons (Dart.forward (.ordinary 60865253744 (by decide)))
    (.cons (Dart.forward (.ordinary 30432626872 (by decide)))
    (.cons (Dart.forward (.ordinary 15216313436 (by decide)))
    (.cons (Dart.forward (.ordinary 7608156718 (by decide)))
    (.cons (Dart.forward (.ordinary 3804078359 (by decide)))
    (.cons (Dart.forward (.ordinary 5706117539 (by decide)))
    (Walk.nil 8559176309)))))))))))

private def betweenPart20 : Walk 8559176309 1203634169 :=
  (.cons (Dart.forward (.ordinary 8559176309 (by decide)))
    (.cons (Dart.forward (.ordinary 12838764464 (by decide)))
    (.cons (Dart.forward (.ordinary 6419382232 (by decide)))
    (.cons (Dart.forward (.ordinary 3209691116 (by decide)))
    (.cons (Dart.forward (.ordinary 1604845558 (by decide)))
    (.cons (Dart.forward (.ordinary 802422779 (by decide)))
    (Walk.nil 1203634169)))))))

private def between : Walk 151991513081 1203634169 := (join betweenPart0 (join betweenPart10 betweenPart20))

private def exitPathPart0 : Walk 133737130 391808 :=
  (.cons (Dart.forward (.ordinary 133737130 (by decide)))
    (.cons (Dart.forward (.ordinary 66868565 (by decide)))
    (.cons (Dart.forward (.ordinary 100302848 (by decide)))
    (.cons (Dart.forward (.ordinary 50151424 (by decide)))
    (.cons (Dart.forward (.ordinary 25075712 (by decide)))
    (.cons (Dart.forward (.ordinary 12537856 (by decide)))
    (.cons (Dart.forward (.ordinary 6268928 (by decide)))
    (.cons (Dart.forward (.ordinary 3134464 (by decide)))
    (.cons (Dart.forward (.ordinary 1567232 (by decide)))
    (.cons (Dart.forward (.ordinary 783616 (by decide)))
    (Walk.nil 391808)))))))))))

private def exitPathPart10 : Walk 391808 1148 :=
  (.cons (Dart.forward (.ordinary 391808 (by decide)))
    (.cons (Dart.forward (.ordinary 195904 (by decide)))
    (.cons (Dart.forward (.ordinary 97952 (by decide)))
    (.cons (Dart.forward (.ordinary 48976 (by decide)))
    (.cons (Dart.forward (.ordinary 24488 (by decide)))
    (.cons (Dart.forward (.ordinary 12244 (by decide)))
    (.cons (Dart.forward (.ordinary 6122 (by decide)))
    (.cons (Dart.forward (.ordinary 3061 (by decide)))
    (.cons (Dart.forward (.ordinary 4592 (by decide)))
    (.cons (Dart.forward (.ordinary 2296 (by decide)))
    (Walk.nil 1148)))))))))))

private def exitPathPart20 : Walk 1148 820 :=
  (.cons (Dart.forward (.ordinary 1148 (by decide)))
    (.cons (Dart.forward (.ordinary 574 (by decide)))
    (.cons (Dart.forward (.ordinary 287 (by decide)))
    (.cons (Dart.forward (.ordinary 431 (by decide)))
    (.cons (Dart.forward (.ordinary 647 (by decide)))
    (.cons (Dart.forward (.ordinary 971 (by decide)))
    (.cons (Dart.forward (.ordinary 1457 (by decide)))
    (.cons (Dart.forward (.ordinary 2186 (by decide)))
    (.cons (Dart.forward (.ordinary 1093 (by decide)))
    (.cons (Dart.forward (.ordinary 1640 (by decide)))
    (Walk.nil 820)))))))))))

private def exitPathPart30 : Walk 820 22 :=
  (.cons (Dart.forward (.ordinary 820 (by decide)))
    (.cons (Dart.forward (.ordinary 410 (by decide)))
    (.cons (Dart.forward (.ordinary 205 (by decide)))
    (.cons (Dart.forward (.ordinary 308 (by decide)))
    (.cons (Dart.forward (.ordinary 154 (by decide)))
    (.cons (Dart.forward (.ordinary 77 (by decide)))
    (.cons (Dart.forward (.ordinary 116 (by decide)))
    (.cons (Dart.forward (.ordinary 58 (by decide)))
    (.cons (Dart.forward (.ordinary 29 (by decide)))
    (.cons (Dart.forward (.ordinary 44 (by decide)))
    (Walk.nil 22)))))))))))

private def exitPathPart40 : Walk 22 2 :=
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

private def exitPathPart50 : Walk 2 1 :=
  (.cons (Dart.forward (.ordinary 2 (by decide)))
    (Walk.nil 1))

private def exitPath : Walk 133737130 1 := (join exitPathPart0 (join exitPathPart10 (join exitPathPart20 (join exitPathPart30 (join exitPathPart40 exitPathPart50)))))

private def restrictedPart0 : Walk 122302 41745749 :=
  (.cons (Dart.backward (.ordinary 244604 (by decide)))
    (.cons (Dart.backward (.ordinary 489208 (by decide)))
    (.cons (Dart.backward (.ordinary 978416 (by decide)))
    (.cons (Dart.backward (.ordinary 1956832 (by decide)))
    (.cons (Dart.backward (.ordinary 3913664 (by decide)))
    (.cons (Dart.backward (.ordinary 7827328 (by decide)))
    (.cons (Dart.backward (.ordinary 15654656 (by decide)))
    (.cons (Dart.backward (.ordinary 31309312 (by decide)))
    (.cons (Dart.backward (.ordinary 62618624 (by decide)))
    (.cons (Dart.backward (.ordinary 41745749 (by decide)))
    (Walk.nil 41745749)))))))))))

private def restrictedPart10 : Walk 41745749 1583246179 :=
  (.cons (Dart.backward (.ordinary 83491498 (by decide)))
    (.cons (Dart.backward (.ordinary 166982996 (by decide)))
    (.cons (Dart.backward (.ordinary 111321997 (by decide)))
    (.cons (Dart.backward (.ordinary 222643994 (by decide)))
    (.cons (Dart.backward (.ordinary 445287988 (by decide)))
    (.cons (Dart.backward (.ordinary 890575976 (by decide)))
    (.cons (Dart.backward (.ordinary 1781151952 (by decide)))
    (.cons (Dart.backward (.ordinary 3562303904 (by decide)))
    (.cons (Dart.backward (.ordinary 2374869269 (by decide)))
    (.cons (Dart.backward (.ordinary 1583246179 (by decide)))
    (Walk.nil 1583246179)))))))))))

private def restrictedPart20 : Walk 1583246179 2223928786 :=
  (.cons (Dart.backward (.ordinary 3166492358 (by decide)))
    (.cons (Dart.backward (.ordinary 2110994905 (by decide)))
    (.cons (Dart.backward (.ordinary 4221989810 (by decide)))
    (.cons (Dart.backward (.ordinary 2814659873 (by decide)))
    (.cons (Dart.backward (.ordinary 1876439915 (by decide)))
    (.cons (Dart.backward (.ordinary 1250959943 (by decide)))
    (.cons (Dart.backward (.ordinary 833973295 (by decide)))
    (.cons (Dart.backward (.ordinary 1667946590 (by decide)))
    (.cons (Dart.backward (.ordinary 1111964393 (by decide)))
    (.cons (Dart.backward (.ordinary 2223928786 (by decide)))
    (Walk.nil 2223928786)))))))))))

private def restrictedPart30 : Walk 2223928786 3123872531 :=
  (.cons (Dart.backward (.ordinary 4447857572 (by decide)))
    (.cons (Dart.backward (.ordinary 2965238381 (by decide)))
    (.cons (Dart.backward (.ordinary 1976825587 (by decide)))
    (.cons (Dart.backward (.ordinary 3953651174 (by decide)))
    (.cons (Dart.backward (.ordinary 2635767449 (by decide)))
    (.cons (Dart.backward (.ordinary 1757178299 (by decide)))
    (.cons (Dart.backward (.ordinary 3514356598 (by decide)))
    (.cons (Dart.backward (.ordinary 7028713196 (by decide)))
    (.cons (Dart.backward (.ordinary 4685808797 (by decide)))
    (.cons (Dart.backward (.ordinary 3123872531 (by decide)))
    (Walk.nil 3123872531)))))))))))

private def restrictedPart40 : Walk 3123872531 39491919380 :=
  (.cons (Dart.backward (.ordinary 2082581687 (by decide)))
    (.cons (Dart.backward (.ordinary 1388387791 (by decide)))
    (.cons (Dart.backward (.ordinary 2776775582 (by decide)))
    (.cons (Dart.backward (.ordinary 1851183721 (by decide)))
    (.cons (Dart.backward (.ordinary 3702367442 (by decide)))
    (.cons (Dart.backward (.ordinary 7404734884 (by decide)))
    (.cons (Dart.backward (.ordinary 14809469768 (by decide)))
    (.cons (Dart.backward (.ordinary 9872979845 (by decide)))
    (.cons (Dart.backward (.ordinary 19745959690 (by decide)))
    (.cons (Dart.backward (.ordinary 39491919380 (by decide)))
    (Walk.nil 39491919380)))))))))))

private def restrictedPart50 : Walk 39491919380 6163652711 :=
  (.cons (Dart.backward (.ordinary 26327946253 (by decide)))
    (.cons (Dart.backward (.ordinary 52655892506 (by decide)))
    (.cons (Dart.backward (.ordinary 35103928337 (by decide)))
    (.cons (Dart.backward (.ordinary 23402618891 (by decide)))
    (.cons (Dart.backward (.ordinary 15601745927 (by decide)))
    (.cons (Dart.backward (.ordinary 10401163951 (by decide)))
    (.cons (Dart.backward (.ordinary 20802327902 (by decide)))
    (.cons (Dart.backward (.ordinary 13868218601 (by decide)))
    (.cons (Dart.backward (.ordinary 9245479067 (by decide)))
    (.cons (Dart.backward (.ordinary 6163652711 (by decide)))
    (Walk.nil 6163652711)))))))))))

private def restrictedPart60 : Walk 6163652711 2885953531 :=
  (.cons (Dart.backward (.ordinary 4109101807 (by decide)))
    (.cons (Dart.backward (.ordinary 8218203614 (by decide)))
    (.cons (Dart.backward (.ordinary 5478802409 (by decide)))
    (.cons (Dart.backward (.ordinary 3652534939 (by decide)))
    (.cons (Dart.backward (.ordinary 7305069878 (by decide)))
    (.cons (Dart.backward (.ordinary 4870046585 (by decide)))
    (.cons (Dart.backward (.ordinary 3246697723 (by decide)))
    (.cons (Dart.backward (.ordinary 6493395446 (by decide)))
    (.cons (Dart.backward (.ordinary 4328930297 (by decide)))
    (.cons (Dart.backward (.ordinary 2885953531 (by decide)))
    (Walk.nil 2885953531)))))))))))

private def restrictedPart70 : Walk 2885953531 168908117 :=
  (.cons (Dart.backward (.ordinary 5771907062 (by decide)))
    (.cons (Dart.backward (.ordinary 3847938041 (by decide)))
    (.cons (Dart.backward (.ordinary 2565292027 (by decide)))
    (.cons (Dart.backward (.ordinary 5130584054 (by decide)))
    (.cons (Dart.backward (.ordinary 3420389369 (by decide)))
    (.cons (Dart.backward (.ordinary 2280259579 (by decide)))
    (.cons (Dart.backward (.ordinary 4560519158 (by decide)))
    (.cons (Dart.backward (.ordinary 3040346105 (by decide)))
    (.cons (Dart.backward (.gate 337816234 (by decide) sparse_337816234))
    (.cons (Dart.forward (.ordinary 337816234 (by decide)))
    (Walk.nil 168908117)))))))))))

private def restrictedPart80 : Walk 168908117 494848 :=
  (.cons (Dart.forward (.ordinary 168908117 (by decide)))
    (.cons (Dart.forward (.ordinary 253362176 (by decide)))
    (.cons (Dart.forward (.ordinary 126681088 (by decide)))
    (.cons (Dart.forward (.ordinary 63340544 (by decide)))
    (.cons (Dart.forward (.ordinary 31670272 (by decide)))
    (.cons (Dart.forward (.ordinary 15835136 (by decide)))
    (.cons (Dart.forward (.ordinary 7917568 (by decide)))
    (.cons (Dart.forward (.ordinary 3958784 (by decide)))
    (.cons (Dart.forward (.ordinary 1979392 (by decide)))
    (.cons (Dart.forward (.ordinary 989696 (by decide)))
    (Walk.nil 494848)))))))))))

private def restrictedPart90 : Walk 494848 1450 :=
  (.cons (Dart.forward (.ordinary 494848 (by decide)))
    (.cons (Dart.forward (.ordinary 247424 (by decide)))
    (.cons (Dart.forward (.ordinary 123712 (by decide)))
    (.cons (Dart.forward (.ordinary 61856 (by decide)))
    (.cons (Dart.forward (.ordinary 30928 (by decide)))
    (.cons (Dart.forward (.ordinary 15464 (by decide)))
    (.cons (Dart.forward (.ordinary 7732 (by decide)))
    (.cons (Dart.forward (.ordinary 3866 (by decide)))
    (.cons (Dart.forward (.ordinary 1933 (by decide)))
    (.cons (Dart.forward (.ordinary 2900 (by decide)))
    (Walk.nil 1450)))))))))))

private def restrictedPart100 : Walk 1450 13 :=
  (.cons (Dart.forward (.ordinary 1450 (by decide)))
    (.cons (Dart.forward (.ordinary 725 (by decide)))
    (.cons (Dart.forward (.ordinary 1088 (by decide)))
    (.cons (Dart.forward (.ordinary 544 (by decide)))
    (.cons (Dart.forward (.ordinary 272 (by decide)))
    (.cons (Dart.forward (.ordinary 136 (by decide)))
    (.cons (Dart.forward (.ordinary 68 (by decide)))
    (.cons (Dart.forward (.ordinary 34 (by decide)))
    (.cons (Dart.forward (.ordinary 17 (by decide)))
    (.cons (Dart.forward (.ordinary 26 (by decide)))
    (Walk.nil 13)))))))))))

private def restrictedPart110 : Walk 13 1 :=
  (.cons (Dart.forward (.ordinary 13 (by decide)))
    (.cons (Dart.forward (.ordinary 20 (by decide)))
    (.cons (Dart.forward (.ordinary 10 (by decide)))
    (.cons (Dart.forward (.ordinary 5 (by decide)))
    (.cons (Dart.forward (.ordinary 8 (by decide)))
    (.cons (Dart.forward (.ordinary 4 (by decide)))
    (.cons (Dart.forward (.ordinary 2 (by decide)))
    (Walk.nil 1))))))))

private def restricted : Walk 122302 1 := (join restrictedPart0 (join restrictedPart10 (join restrictedPart20 (join restrictedPart30 (join restrictedPart40 (join restrictedPart50 (join restrictedPart60 (join restrictedPart70 (join restrictedPart80 (join restrictedPart90 (join restrictedPart100 restrictedPart110)))))))))))

private def large : Walk 122302 1 :=
  join entry (.cons (Dart.forward (.gate 16887945898 (by decide) sparse_16887945898))
    (join between (.cons (Dart.backward (.gate 133737130 (by decide) sparse_133737130)) exitPath)))

private def small : Walk 61151 1 :=
  .cons (Dart.backward (.ordinary 122302 (by decide))) restricted

theorem smaller_walk : ∃ p : Walk 61151 1, p.length=118 ∧ p.safe ∧ peak p=337816234 :=
  ⟨small,by decide +kernel,(legal_iff _).mp (by decide +kernel),by decide +kernel⟩

theorem band_walk : ∃ p : Walk 122302 1, p.length=104 ∧ p.safe ∧ peak p=16887945898 :=
  ⟨large,by decide +kernel,(legal_iff _).mp (by decide +kernel),by decide +kernel⟩

theorem restricted_walk : ∃ p : Walk 122302 1, p.length=117 ∧ p.safe ∧ p.allBelow (cutoff 61151) :=
  ⟨restricted,by decide +kernel,(legal_iff _).mp (by decide +kernel),
    (allBelow_iff_peak _ (by decide)).mpr (by decide +kernel)⟩

theorem band_entry : cutoff 61151 ≤ 16887945898 ∧ 16887945898 < cutoff 122302 ∧
    ∃ p : Walk 122302 16887945898, p.length=25 ∧ p.safe ∧ p.allBelow (cutoff 61151) ∧
      verticesAbove 61151 p :=
  ⟨by decide,by decide,entry,by decide +kernel,(legal_iff _).mp (by decide +kernel),
    (allBelow_iff_peak _ (by decide)).mpr (by decide +kernel),(above_iff _ _).mp (by decide +kernel)⟩

theorem ordinary_between : ∃ p : Walk 151991513081 1203634169, p.length=26 ∧ peak p=0 :=
  ⟨between,by decide +kernel,by decide +kernel⟩

theorem bounds (R : Reachability) : distance R 61151 ≤ 118 ∧ distance R 122302 ≤ 104 := by
  obtain ⟨p,hp,hs,_⟩ := smaller_walk
  obtain ⟨q,hq,ht,_⟩ := band_walk
  exact ⟨hp ▸ distance_le R (by decide) p hs,hq ▸ distance_le R (by decide) q ht⟩

end CollatzConjecture.SuffixSafeWallet.Band61151
