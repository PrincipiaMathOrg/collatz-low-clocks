import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Raw24NineTritBuyers
open Row314DirectAffineCoupons
open Row314Shared54Coupons (carry_price)
open Row314RunOneSourceOriginalClient (Witness)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
abbrev source (s : ℕ) := 273737926450+990677827584*s
abbrev tube (s : ℕ) := 321148848+1162261467*s
abbrev buyer (s : ℕ) := 82+576*(14923+16384*tube s)

private theorem pay_source {P : ℕ → Prop} (inv : ∀ k, P k ↔ P (shortcutStep k))
    (s : ℕ) (w : Witness (source s)) (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer s)) :
    ThreeLowPairRank.Q P (buyer s) := by
  apply Row314RunOneSourceOriginalClient.consume (tube s) _ inv prior
  intro h v hs phase
  have eqn : v=s := by dsimp [tube] at phase; omega
  subst v
  exact Row314RunOneSourceOriginalClient.funded_of_witness hs (Row314RunOneSourceOriginalClient.selected_stock _) w

private theorem carry0 (k : ℕ) : stock (161263650115691931270034 + 255007790074960841539584 * k) = 2^30 * (161263650115691931270034 + 255007790074960841539584 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (597947188997087696818 + 945539748965690376192 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace243_166,.breplace243_166,Row314IndependentOwnOne.replace243_166[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(7040084897700 + 11132555231232 * k),?_⟩
    change (597947188997087696818 + 945539748965690376192 * k) = 143005618 + 84934656 * (7040084897700 + 11132555231232 * k)
    omega
  have edge : Row314CarrySix.Edge (597947188997087696818 + 945539748965690376192 * k) (161263650115691931270034 + 255007790074960841539584 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b729_659,Row314FootRank.b729_659[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(178001158894974 + 281474976710656 * k),?_,?_⟩
    · change (597947188997087696818 + 945539748965690376192 * k) = 6396850 + 3359232 * (178001158894974 + 281474976710656 * k)
      omega
    · change (161263650115691931270034 + 255007790074960841539584 * k) = 1725201298 + 905969664 * (178001158894974 + 281474976710656 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b729_659,.of729_659,by decide +kernel,Row314FootRank.b729_659[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (161263650115691931270034 + 255007790074960841539584 * k) % 905969664 = 1725201298 % 905969664
    omega
  · exact Or.inr ⟨(597947188997087696818 + 945539748965690376192 * k), Or.inl unit, edge⟩


private theorem bought0 (k : ℕ) : Witness (source (12447+19683*k)) := by
  have addr : source (12447+19683*k) = val (12331240657864498,19499511680335872) k := by dsimp [source,val]; omega
  rw [addr]
  apply grant (s:=(12331240657864498,19499511680335872)) (d:=(161263650115691931270034,255007790074960841539584)) (hs:=24) (hd:=73) (fee:=2^30) (cross:=false)
  · intro j
    exact (carry0 j).le
  · decide +kernel

private theorem carry1 (k : ℕ) : stock (5218594681118946961042 + 47813960639055157788672 * k) = 2^30 * (5218594681118946961042 + 47813960639055157788672 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (2935459508129407665586 + 26895352859468526256128 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace243_142,.breplace243_142,Row314IndependentOwnOne.replace243_142[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(1215048758572 + 11132555231232 * k),?_⟩
    change (2935459508129407665586 + 26895352859468526256128 * k) = 3829106098 + 2415919104 * (1215048758572 + 11132555231232 * k)
    omega
  have edge : Row314CarrySix.Edge (2935459508129407665586 + 26895352859468526256128 * k) (5218594681118946961042 + 47813960639055157788672 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b81_73,Row314FootRank.b81_73[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(7864635599197871 + 72057594037927936 * k),?_,?_⟩
    · change (2935459508129407665586 + 26895352859468526256128 * k) = 710578 + 373248 * (7864635599197871 + 72057594037927936 * k)
      omega
    · change (5218594681118946961042 + 47813960639055157788672 * k) = 1263250 + 663552 * (7864635599197871 + 72057594037927936 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b81_73,.of81_73,by decide +kernel,Row314FootRank.b81_73[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (5218594681118946961042 + 47813960639055157788672 * k) % 663552 = 1263250 % 663552
    omega
  · exact Or.inr ⟨(2935459508129407665586 + 26895352859468526256128 * k), Or.inl unit, edge⟩


private theorem bought1 (k : ℕ) : Witness (source (2148+19683*k)) := by
  have addr : source (2148+19683*k) = val (2128249711576882,19499511680335872) k := by dsimp [source,val]; omega
  rw [addr]
  apply grant (s:=(2128249711576882,19499511680335872)) (d:=(5218594681118946961042,47813960639055157788672)) (hs:=24) (hd:=69) (fee:=2^30) (cross:=false)
  · intro j
    exact (carry1 j).le
  · decide +kernel

private theorem carry2 (k : ℕ) : stock (313406460714401061399442 + 510015580149921683079168 * k) = 2^30 * (313406460714401061399442 + 510015580149921683079168 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (12395470370051995104178 + 20171514644601394692096 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace729_294,.breplace729_294,Row314IndependentOwnOne.replace729_294[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(54727970980060 + 89060441849856 * k),?_⟩
    change (12395470370051995104178 + 20171514644601394692096 * k) = 317879218 + 226492416 * (54727970980060 + 89060441849856 * k)
    omega
  have edge : Row314CarrySix.Edge (12395470370051995104178 + 20171514644601394692096 * k) (313406460714401061399442 + 510015580149921683079168 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b243_65,Row314FootRank.b243_65[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(11069914525152172 + 18014398509481984 * k),?_,?_⟩
    · change (12395470370051995104178 + 20171514644601394692096 * k) = 1420210 + 1119744 * (11069914525152172 + 18014398509481984 * k)
      omega
    · change (313406460714401061399442 + 510015580149921683079168 * k) = 35908498 + 28311552 * (11069914525152172 + 18014398509481984 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b243_65,.of243_65,by decide +kernel,Row314FootRank.b243_65[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (313406460714401061399442 + 510015580149921683079168 * k) % 28311552 = 35908498 % 28311552
    omega
  · exact Or.inr ⟨(12395470370051995104178 + 20171514644601394692096 * k), Or.inl unit, edge⟩


private theorem bought2 (k : ℕ) : Witness (source (12095+19683*k)) := by
  have addr : source (12095+19683*k) = val (11982522062554930,19499511680335872) k := by dsimp [source,val]; omega
  rw [addr]
  apply grant (s:=(11982522062554930,19499511680335872)) (d:=(313406460714401061399442,510015580149921683079168)) (hs:=24) (hd:=74) (fee:=2^30) (cross:=true)
  · intro j
    exact (carry2 j).le
  · decide +kernel

private theorem carry3 (k : ℕ) : stock (143401267331093833706386 + 510015580149921683079168 * k) = 2^30 * (143401267331093833706386 + 510015580149921683079168 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (5671632155184863540146 + 20171514644601394692096 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace729_294,.breplace729_294,Row314IndependentOwnOne.replace729_294[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(25041157030108 + 89060441849856 * k),?_⟩
    change (5671632155184863540146 + 20171514644601394692096 * k) = 317879218 + 226492416 * (25041157030108 + 89060441849856 * k)
    omega
  have edge : Row314CarrySix.Edge (5671632155184863540146 + 20171514644601394692096 * k) (143401267331093833706386 + 510015580149921683079168 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b243_227,Row314FootRank.b243_227[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(5065115021991510 + 18014398509481984 * k),?_,?_⟩
    · change (5671632155184863540146 + 20171514644601394692096 * k) = 2166706 + 1119744 * (5065115021991510 + 18014398509481984 * k)
      omega
    · change (143401267331093833706386 + 510015580149921683079168 * k) = 54782866 + 28311552 * (5065115021991510 + 18014398509481984 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b243_227,.of243_227,by decide +kernel,Row314FootRank.b243_227[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (143401267331093833706386 + 510015580149921683079168 * k) % 28311552 = 54782866 % 28311552
    omega
  · exact Or.inr ⟨(5671632155184863540146 + 20171514644601394692096 * k), Or.inl unit, edge⟩


private theorem bought3 (k : ℕ) : Witness (source (5534+19683*k)) := by
  have addr : source (5534+19683*k) = val (5482684835776306,19499511680335872) k := by dsimp [source,val]; omega
  rw [addr]
  apply grant (s:=(5482684835776306,19499511680335872)) (d:=(143401267331093833706386,510015580149921683079168)) (hs:=24) (hd:=74) (fee:=2^30) (cross:=true)
  · intro j
    exact (carry3 j).le
  · decide +kernel

private theorem carry4 (k : ℕ) : stock (961763067298626030683794 + 24480747847196240787800064 * k) = 2^30 * (961763067298626030683794 + 24480747847196240787800064 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (528312231792458146738 + 13447676429734263128064 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace243_119,.breplace243_119,Row314IndependentOwnOne.replace243_119[1]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(437359207033 + 11132555231232 * k),?_⟩
    change (528312231792458146738 + 13447676429734263128064 * k) = 1800217522 + 1207959552 * (437359207033 + 11132555231232 * k)
    omega
  have edge : Row314CarrySix.Edge (528312231792458146738 + 13447676429734263128064 * k) (961763067298626030683794 + 24480747847196240787800064 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b81_46,Row314FootRank.b81_46[18]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(1415445579862337 + 36028797018963968 * k),?_,?_⟩
    · change (528312231792458146738 + 13447676429734263128064 * k) = 586162 + 373248 * (1415445579862337 + 36028797018963968 * k)
      omega
    · change (961763067298626030683794 + 24480747847196240787800064 * k) = 1067075218 + 679477248 * (1415445579862337 + 36028797018963968 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b81_46,.of81_46,by decide +kernel,Row314FootRank.b81_46[18]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (961763067298626030683794 + 24480747847196240787800064 * k) % 679477248 = 1067075218 % 679477248
    omega
  · exact Or.inr ⟨(528312231792458146738 + 13447676429734263128064 * k), Or.inl unit, edge⟩


private theorem bought4 (k : ℕ) : Witness (source (773+19683*k)) := by
  have addr : source (773+19683*k) = val (766067698648882,19499511680335872) k := by dsimp [source,val]; omega
  rw [addr]
  apply grant (s:=(766067698648882,19499511680335872)) (d:=(961763067298626030683794,24480747847196240787800064)) (hs:=24) (hd:=78) (fee:=2^30) (cross:=false)
  · intro j
    exact (carry4 j).le
  · decide +kernel

private theorem carry5 (k : ℕ) : stock (39598855158498992146 + 70039981404865953792 * k) = 2^30 * (39598855158498992146 + 70039981404865953792 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (338291782154833186738 + 598349372392350941184 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace729_512,.breplace729_512,Row314IndependentOwnOne.replace729_512[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(4480835890170 + 7925422620672 * k),?_⟩
    change (338291782154833186738 + 598349372392350941184 * k) = 128536498 + 75497472 * (4480835890170 + 7925422620672 * k)
    omega
  have edge : Row314CarrySix.Edge (338291782154833186738 + 598349372392350941184 * k) (39598855158498992146 + 70039981404865953792 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b59049_34521,Row314FootRank.b59049_34521[15]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(1243272794195 + 2199023255552 * k),?_,?_⟩
    · change (338291782154833186738 + 598349372392350941184 * k) = 703269298 + 272097792 * (1243272794195 + 2199023255552 * k)
      omega
    · change (39598855158498992146 + 70039981404865953792 * k) = 82321426 + 31850496 * (1243272794195 + 2199023255552 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b59049_34521,.of59049_34521,by decide +kernel,Row314FootRank.b59049_34521[15]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (39598855158498992146 + 70039981404865953792 * k) % 31850496 = 82321426 % 31850496
    omega
  · exact Or.inr ⟨(338291782154833186738 + 598349372392350941184 * k), Or.inl unit, edge⟩


private theorem bought5 (k : ℕ) : Witness (source (11128+19683*k)) := by
  have addr : source (11128+19683*k) = val (11024536603281202,19499511680335872) k := by dsimp [source,val]; omega
  rw [addr]
  apply grant (s:=(11024536603281202,19499511680335872)) (d:=(39598855158498992146,70039981404865953792)) (hs:=24) (hd:=58) (fee:=2^30) (cross:=false)
  · intro j
    exact (carry5 j).le
  · decide +kernel

theorem original (r k : ℕ) (licence : r ∈ ([12447, 2148, 12095, 5534, 773, 11128] : List ℕ))
    {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (r+19683*k))) :
    ThreeLowPairRank.Q P (buyer (r+19683*k)) := by
  apply pay_source inv _ _ prior
  simp only [List.mem_cons,List.not_mem_nil,or_false] at licence
  rcases licence with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bought0 k
  · exact bought1 k
  · exact bought2 k
  · exact bought3 k
  · exact bought4 k
  · exact bought5 k

#print axioms original
end CollatzConjecture.Row314Raw24NineTritBuyers
