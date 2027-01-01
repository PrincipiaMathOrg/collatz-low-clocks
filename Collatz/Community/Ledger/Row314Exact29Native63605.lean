import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient
import Collatz.Community.Ledger.Row314Shared54Source
import Collatz.Community.Ledger.Row314BoardCrestTriple

namespace CollatzConjecture.Row314Exact29Native63605
open Row314DirectAffineCoupons (stock)
open Row314Shared54Coupons (priced carry_price)
open Row314RunOneSourceOriginalClient (Witness)
open Row314SmallerTransfers (Meets)
open Row314AffineWordReplay (sound)
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

abbrev t (k : ℕ) := 63605 + 177147*k
abbrev issuer (k : ℕ) := 39920627478251314 + 129850124217090048*t k
abbrev sourceIndex (k : ℕ) := 40296 + 131072*t k
abbrev tubeIndex (k : ℕ) := 321148848 + 1162261467*sourceIndex k
abbrev buyer (k : ℕ) := 82 + 576*(14923+16384*tubeIndex k)

private theorem lift {x y X Y h g : ℕ} (left : shortcutStep^[h] x=X)
    (right : shortcutStep^[g] y=Y) (hit : Meets X Y) : Meets x y := by
  obtain ⟨i,j,eqn⟩ := hit
  refine ⟨i+h,j+g,?_⟩
  rw [Function.iterate_add_apply shortcutStep i h,Function.iterate_add_apply shortcutStep j g,left,right,eqn]

private theorem flip {x y : ℕ} (hit : Meets x y) : Meets y x := by
  obtain ⟨i,j,eqn⟩ := hit
  exact ⟨j,i,eqn.symm⟩

private theorem wallet0 (k : ℕ) : stock (2000191962259714210005125170 + 5570730176784211237046059008 * k) = (2000191962259714210005125170 + 5570730176784211237046059008 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_22194,.b41472_22194Path,Row314JointInterior.b41472_22194[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (2000191962259714210005125170 + 5570730176784211237046059008 * k) % 301989888 = 463603762 % 301989888
  omega


private theorem carry1 (k : ℕ) : stock (1296124391544294808198427668498 + 3609833154556168881605846237184 * k) = 2^30 * (1296124391544294808198427668498 + 3609833154556168881605846237184 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (615152787393093043734800631730 + 1713260657338181715293399678976 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace729_298,.breplace729_298,Row314IndependentOwnOne.replace729_298[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(7242659432129719154154 + 20171514644601394692096 * k),?_⟩
    change (615152787393093043734800631730 + 1713260657338181715293399678976 * k) = 119670706 + 84934656 * (7242659432129719154154 + 20171514644601394692096 * k)
    omega
  have edge : Row314CarrySix.Edge (615152787393093043734800631730 + 1713260657338181715293399678976 * k) (1296124391544294808198427668498 + 3609833154556168881605846237184 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b243_23,Row314FootRank.b243_23[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(549369130259320919544824 + 1530046740449765049237504 * k),?_,?_⟩
    · change (615152787393093043734800631730 + 1713260657338181715293399678976 * k) = 1226674 + 1119744 * (549369130259320919544824 + 1530046740449765049237504 * k)
      omega
    · change (1296124391544294808198427668498 + 3609833154556168881605846237184 * k) = 2584594 + 2359296 * (549369130259320919544824 + 1530046740449765049237504 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b243_23,.of243_23,by decide +kernel,Row314FootRank.b243_23[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (1296124391544294808198427668498 + 3609833154556168881605846237184 * k) % 2359296 = 2584594 % 2359296
    omega
  · exact Or.inr ⟨(615152787393093043734800631730 + 1713260657338181715293399678976 * k), Or.inl unit, edge⟩


theorem witness (k : ℕ) : Witness (issuer k) := by
  have sl : shortcutStep^[41] (issuer k) = (13095768755265384044 + 36472996377170786403 * k) := by
    rw [show (issuer k) = (8259157071455490754354 + 23002559954684850733056 * k) by dsimp [issuer,t]; omega]
    exact (sound 41 8259157071455490754354 23002559954684850733056 13095768755265384044 36472996377170786403 (by decide +kernel) k).trans (by omega)
  have su : shortcutStep^[41] (9*issuer k-1) = 3*(117861918797388456256 + 328256967394537077627 * k)+2 := by
    rw [show (9*issuer k-1) = (74332413643099416789185 + 207023039592163656597504 * k) by dsimp [issuer,t]; omega]
    exact (sound 41 74332413643099416789185 207023039592163656597504 353585756392165368770 984770902183611232881 (by decide +kernel) k).trans (by omega)
  have d00 : shortcutStep^[89] (2000191962259714210005125170 + 5570730176784211237046059008 * k) = (13095768755265384044 + 36472996377170786403 * k) := by
    rw [show (2000191962259714210005125170 + 5570730176784211237046059008 * k) = (2000191962259714210005125170 + 5570730176784211237046059008 * k) by first | rfl | omega]
    exact (sound 89 2000191962259714210005125170 5570730176784211237046059008 13095768755265384044 36472996377170786403 (by decide +kernel) k).trans (by omega)
  have d01 : shortcutStep^[89] (9*(2000191962259714210005125170 + 5570730176784211237046059008 * k)-1) = (117861918797388456256 + 328256967394537077627 * k) := by
    rw [show (9*(2000191962259714210005125170 + 5570730176784211237046059008 * k)-1) = (18001727660337427890046126529 + 50136571591057901133414531072 * k) by first | rfl | omega]
    exact (sound 89 18001727660337427890046126529 50136571591057901133414531072 117861918797388456256 328256967394537077627 (by decide +kernel) k).trans (by omega)
  have d10 : shortcutStep^[92] (1296124391544294808198427668498 + 3609833154556168881605846237184 * k) = (13095768755265384044 + 36472996377170786403 * k) := by
    rw [show (1296124391544294808198427668498 + 3609833154556168881605846237184 * k) = (1296124391544294808198427668498 + 3609833154556168881605846237184 * k) by first | rfl | omega]
    exact (sound 92 1296124391544294808198427668498 3609833154556168881605846237184 13095768755265384044 36472996377170786403 (by decide +kernel) k).trans (by omega)
  have d11 : shortcutStep^[92] (9*(1296124391544294808198427668498 + 3609833154556168881605846237184 * k)-1) = 9*(117861918797388456256 + 328256967394537077627 * k)+8 := by
    rw [show (9*(1296124391544294808198427668498 + 3609833154556168881605846237184 * k)-1) = (11665119523898653273785849016481 + 32488498391005519934452616134656 * k) by first | rfl | omega]
    exact (sound 92 11665119523898653273785849016481 32488498391005519934452616134656 1060757269176496106312 2954312706550833698643 (by decide +kernel) k).trans (by omega)
  rcases Row314BoardCrestTriple.meets (117861918797388456256 + 328256967394537077627 * k) with low | high
  · refine ⟨(2000191962259714210005125170 + 5570730176784211237046059008 * k),by omega,by omega,?_,Or.inl ⟨⟨41,89,sl.trans d00.symm⟩,lift su d01 (flip low)⟩⟩
    change stock (2000191962259714210005125170 + 5570730176784211237046059008 * k) < 2^65 * issuer k
    rw [wallet0]; dsimp [issuer,t]; omega
  · refine ⟨(1296124391544294808198427668498 + 3609833154556168881605846237184 * k),by omega,by omega,?_,Or.inl ⟨⟨41,92,sl.trans d10.symm⟩,lift su d11 high⟩⟩
    change stock (1296124391544294808198427668498 + 3609833154556168881605846237184 * k) < 2^65 * issuer k
    rw [carry1]; dsimp [issuer,t]; omega

theorem original (k : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer k)) :
    ThreeLowPairRank.Q P (buyer k) := by
  apply Row314RunOneSourceOriginalClient.consume (tubeIndex k) _ inv prior
  intro h v at_source marked
  have hv : v=sourceIndex k := by dsimp [tubeIndex] at marked; omega
  subst v
  have hs : 273737926450+990677827584*sourceIndex k=issuer k := by dsimp [sourceIndex,t,issuer]; omega
  rw [hs] at at_source
  apply Row314RunOneSourceOriginalClient.funded_of_witness at_source _ (witness k)
  rw [←hs]
  exact Row314RunOneSourceOriginalClient.selected_stock _

#print axioms witness
#print axioms original
end CollatzConjecture.Row314Exact29Native63605
