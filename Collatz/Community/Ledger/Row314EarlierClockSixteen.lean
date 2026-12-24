import Collatz.Community.Ledger.Row314Shared54Source
import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient
import Collatz.Community.Ledger.Row314CofactorCharge

namespace CollatzConjecture.Row314EarlierClockSixteen
open Row314DirectAffineCoupons
open Row314Shared54Coupons (carry_price)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

abbrev native : Form := (364545938020976434,519400496868360192)
abbrev Span (r : ℕ) : Prop := ∀ k, Bought (val native (r+19683*k))
private theorem coupon {r h : ℕ} {d : Form} {cross : Bool}
    (wallet : ∀ k, stock (val d k) = 2^30 * val d k)
    (ok : valid (cut native r 19683) d 27 h (2^30) cross = true) : Span r := by
  intro k
  rw [← val_cut]
  exact grant (fun n => (wallet n).le) ok k

private theorem carry0 (k : ℕ) : stock (176431235726098 + 356241767399424 * k) = 2^30 * (176431235726098 + 356241767399424 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (40886678962 + 82556485632 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace729_271,.breplace729_271,Row314IndependentOwnOne.replace729_271[7]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(12 + 27 * k),?_⟩
    change (40886678962 + 82556485632 * k) = 4194907570 + 3057647616 * (12 + 27 * k)
    omega
  have edge : Row314CarrySix.Edge (40886678962 + 82556485632 * k) (176431235726098 + 356241767399424 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b2187_318,Row314FootRank.b2187_318[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(4056 + 8192 * k),?_,?_⟩
    · change (40886678962 + 82556485632 * k) = 11543986 + 10077696 * (4056 + 8192 * k)
      omega
    · change (176431235726098 + 356241767399424 * k) = 49813781266 + 43486543872 * (4056 + 8192 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b2187_318,.of2187_318,by decide +kernel,Row314FootRank.b2187_318[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (176431235726098 + 356241767399424 * k) % 43486543872 = 49813781266 % 43486543872
    omega
  · exact Or.inr ⟨(40886678962 + 82556485632 * k), Or.inl unit, edge⟩

private theorem funded12659 : Span 12659 := by
  apply coupon (d:=(16510368992111150950030332001042,25669924654621645380308239908864)) (h:=82) (cross:=false)
  · intro k
    change stock (16510368992111150950030332001042+25669924654621645380308239908864*k) = 2^30 * (16510368992111150950030332001042+25669924654621645380308239908864*k)
    rw [show 16510368992111150950030332001042+25669924654621645380308239908864*k=176431235726098+356241767399424*(46345966427904731+72057594037927936*k) by omega]
    exact carry0 (46345966427904731+72057594037927936*k)
  · decide +kernel


private theorem carry1 (k : ℕ) : stock (2546458848658 + 4947802324992 * k) = 2^30 * (2546458848658 + 4947802324992 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (33571478962 + 65229815808 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace729_653,.breplace729_653,Row314IndependentOwnOne.replace729_653[5]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(12 + 27 * k),?_⟩
    change (33571478962 + 65229815808 * k) = 4580449714 + 2415919104 * (12 + 27 * k)
    omega
  have edge : Row314CarrySix.Edge (33571478962 + 65229815808 * k) (2546458848658 + 4947802324992 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b27_13,Row314FootRank.b27_13[23]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(269831 + 524288 * k),?_,?_⟩
    · change (33571478962 + 65229815808 * k) = 185266 + 124416 * (269831 + 524288 * k)
      omega
    · change (2546458848658 + 4947802324992 * k) = 14052754 + 9437184 * (269831 + 524288 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b27_13,.of27_13,by decide +kernel,Row314FootRank.b27_13[23]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (2546458848658 + 4947802324992 * k) % 9437184 = 14052754 % 9437184
    omega
  · exact Or.inr ⟨(33571478962 + 65229815808 * k), Or.inl unit, edge⟩

private theorem funded16926 : Span 16926 := by
  apply coupon (d:=(306600705468476988734795312530,356526731314189519170947776512)) (h:=79) (cross:=false)
  · intro k
    change stock (306600705468476988734795312530+356526731314189519170947776512*k) = 2^30 * (306600705468476988734795312530+356526731314189519170947776512*k)
    rw [show 306600705468476988734795312530+356526731314189519170947776512*k=2546458848658+4947802324992*(61967048262982641+72057594037927936*k) by omega]
    exact carry1 (61967048262982641+72057594037927936*k)
  · decide +kernel


private theorem carry2 (k : ℕ) : stock (707250885778 + 1236950581248 * k) = 2^30 * (707250885778 + 1236950581248 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (1311202738 + 2293235712 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace729_319,.breplace729_319,Row314IndependentOwnOne.replace729_319[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(14 + 27 * k),?_⟩
    change (1311202738 + 2293235712 * k) = 122117554 + 84934656 * (14 + 27 * k)
    omega
  have edge : Row314CarrySix.Edge (1311202738 + 2293235712 * k) (707250885778 + 1236950581248 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b243_239,Row314FootRank.b243_239[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(1169 + 2048 * k),?_,?_⟩
    · change (1311202738 + 2293235712 * k) = 2222002 + 1119744 * (1169 + 2048 * k)
      omega
    · change (707250885778 + 1236950581248 * k) = 1198527634 + 603979776 * (1169 + 2048 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b243_239,.of243_239,by decide +kernel,Row314FootRank.b243_239[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (707250885778 + 1236950581248 * k) % 603979776 = 1198527634 % 603979776
    omega
  · exact Or.inr ⟨(1311202738 + 2293235712 * k), Or.inl unit, edge⟩

private theorem funded7325 : Span 7325 := by
  apply coupon (d:=(33173405202312896861590000786,89131682828547379792736944128)) (h:=77) (cross:=false)
  · intro k
    change stock (33173405202312896861590000786+89131682828547379792736944128*k) = 2^30 * (33173405202312896861590000786+89131682828547379792736944128*k)
    rw [show 33173405202312896861590000786+89131682828547379792736944128*k=707250885778+1236950581248*(26818698907795621+72057594037927936*k) by omega]
    exact carry2 (26818698907795621+72057594037927936*k)
  · decide +kernel


private theorem carry3 (k : ℕ) : stock (49756972690 + 347892350976 * k) = 2^30 * (49756972690 + 347892350976 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (27988297138 + 195689447424 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace243_142,.breplace243_142,Row314IndependentOwnOne.replace243_142[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(10 + 81 * k),?_⟩
    change (27988297138 + 195689447424 * k) = 3829106098 + 2415919104 * (10 + 81 * k)
    omega
  have edge : Row314CarrySix.Edge (27988297138 + 195689447424 * k) (49756972690 + 347892350976 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b81_64,Row314FootRank.b81_64[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(74984 + 524288 * k),?_,?_⟩
    · change (27988297138 + 195689447424 * k) = 669106 + 373248 * (74984 + 524288 * k)
      omega
    · change (49756972690 + 347892350976 * k) = 1189522 + 663552 * (74984 + 524288 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b81_64,.of81_64,by decide +kernel,Row314FootRank.b81_64[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (49756972690 + 347892350976 * k) % 663552 = 1189522 % 663552
    omega
  · exact Or.inr ⟨(27988297138 + 195689447424 * k), Or.inl unit, edge⟩

private theorem funded8435 : Span 8435 := by
  apply coupon (d:=(10743717171593683420447712914,25068285795528950566707265536)) (h:=72) (cross:=false)
  · intro k
    change stock (10743717171593683420447712914+25068285795528950566707265536*k) = 2^30 * (10743717171593683420447712914+25068285795528950566707265536*k)
    rw [show 10743717171593683420447712914+25068285795528950566707265536*k=49756972690+347892350976*(30882303509843074+72057594037927936*k) by omega]
    exact carry3 (30882303509843074+72057594037927936*k)
  · decide +kernel


private theorem carry4 (k : ℕ) : stock (36725080465810 + 39582418599936 * k) = 2^30 * (36725080465810 + 39582418599936 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (4255387570 + 4586471424 * k) := by
    refine ⟨by omega,Row314JointOwnOne.tickets81_37,.btickets81_37,Row314JointOwnOne.tickets81_37[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(224 + 243 * k),?_⟩
    change (4255387570 + 4586471424 * k) = 27529138 + 18874368 * (224 + 243 * k)
    omega
  have edge : Row314CarrySix.Edge (4255387570 + 4586471424 * k) (36725080465810 + 39582418599936 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b243_78,Row314FootRank.b243_78[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(3799 + 4096 * k),?_,?_⟩
    · change (4255387570 + 4586471424 * k) = 1480114 + 1119744 * (3799 + 4096 * k)
      omega
    · change (36725080465810 + 39582418599936 * k) = 12773761426 + 9663676416 * (3799 + 4096 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b243_78,.of243_78,by decide +kernel,Row314FootRank.b243_78[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (36725080465810 + 39582418599936 * k) % 9663676416 = 12773761426 % 9663676416
    omega
  · exact Or.inr ⟨(4255387570 + 4586471424 * k), Or.inl unit, edge⟩

private theorem funded2030 : Span 2030 := by
  apply coupon (d:=(294263880944923229872084492690,2852213850513516153367582212096)) (h:=82) (cross:=false)
  · intro k
    change stock (294263880944923229872084492690+2852213850513516153367582212096*k) = 2^30 * (294263880944923229872084492690+2852213850513516153367582212096*k)
    rw [show 294263880944923229872084492690+2852213850513516153367582212096*k=36725080465810+39582418599936*(7434206684515205+72057594037927936*k) by omega]
    exact carry4 (7434206684515205+72057594037927936*k)
  · decide +kernel


private theorem carry5 (k : ℕ) : stock (520380900370 + 618475290624 * k) = 2^30 * (520380900370 + 618475290624 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (3859025842 + 4586471424 * k) := by
    refine ⟨by omega,Row314JointOwnOne.tickets81_37,.btickets81_37,Row314JointOwnOne.tickets81_37[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(203 + 243 * k),?_⟩
    change (3859025842 + 4586471424 * k) = 27529138 + 18874368 * (203 + 243 * k)
    omega
  have edge : Row314CarrySix.Edge (3859025842 + 4586471424 * k) (520380900370 + 618475290624 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b243_84,Row314FootRank.b243_84[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(3445 + 4096 * k),?_,?_⟩
    · change (3859025842 + 4586471424 * k) = 1507762 + 1119744 * (3445 + 4096 * k)
      omega
    · change (520380900370 + 618475290624 * k) = 203318290 + 150994944 * (3445 + 4096 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b243_84,.of243_84,by decide +kernel,Row314FootRank.b243_84[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (520380900370 + 618475290624 * k) % 150994944 = 203318290 % 150994944
    omega
  · exact Or.inr ⟨(3859025842 + 4586471424 * k), Or.inl unit, edge⟩

private theorem funded16367 : Span 16367 := by
  apply coupon (d:=(37059411947692174897439466514,44565841414273689896368472064)) (h:=76) (cross:=false)
  · intro k
    change stock (37059411947692174897439466514+44565841414273689896368472064*k) = 2^30 * (37059411947692174897439466514+44565841414273689896368472064*k)
    rw [show 37059411947692174897439466514+44565841414273689896368472064*k=520380900370+618475290624*(59920602341771356+72057594037927936*k) by omega]
    exact carry5 (59920602341771356+72057594037927936*k)
  · decide +kernel


private theorem carry6 (k : ℕ) : stock (570435833746 + 618475290624 * k) = 2^30 * (570435833746 + 618475290624 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (135367097266 + 146767085568 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace729_658,.breplace729_658,Row314IndependentOwnOne.replace729_658[28]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(22 + 27 * k),?_⟩
    change (135367097266 + 146767085568 * k) = 15779101618 + 5435817984 * (22 + 27 * k)
    omega
  have edge : Row314CarrySix.Edge (135367097266 + 146767085568 * k) (570435833746 + 618475290624 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b243_27,Row314FootRank.b243_27[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(120890 + 131072 * k),?_,?_⟩
    · change (135367097266 + 146767085568 * k) = 1245106 + 1119744 * (120890 + 131072 * k)
      omega
    · change (570435833746 + 618475290624 * k) = 5246866 + 4718592 * (120890 + 131072 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b243_27,.of243_27,by decide +kernel,Row314FootRank.b243_27[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (570435833746 + 618475290624 * k) % 4718592 = 5246866 % 4718592
    omega
  · exact Or.inr ⟨(135367097266 + 146767085568 * k), Or.inl unit, edge⟩

private theorem funded8957 : Span 8957 := by
  apply coupon (d:=(81127372958727233932661624722,178263365657094759585473888256)) (h:=78) (cross:=false)
  · intro k
    change stock (81127372958727233932661624722+178263365657094759585473888256*k) = 2^30 * (81127372958727233932661624722+178263365657094759585473888256*k)
    rw [show 81127372958727233932661624722+178263365657094759585473888256*k=570435833746+618475290624*(131173183777277774+288230376151711744*k) by omega]
    exact carry6 (131173183777277774+288230376151711744*k)
  · decide +kernel


private theorem carry7 (k : ℕ) : stock (1567355143186 + 4947802324992 * k) = 2^30 * (1567355143186 + 4947802324992 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (123980240818 + 391378894848 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace243_160,.breplace243_160,Row314IndependentOwnOne.replace243_160[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(23 + 81 * k),?_⟩
    change (123980240818 + 391378894848 * k) = 12847962034 + 4831838208 * (23 + 81 * k)
    omega
  have edge : Row314CarrySix.Edge (123980240818 + 391378894848 * k) (1567355143186 + 4947802324992 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b81_69,Row314FootRank.b81_69[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(332164 + 1048576 * k),?_,?_⟩
    · change (123980240818 + 391378894848 * k) = 692146 + 373248 * (332164 + 1048576 * k)
      omega
    · change (1567355143186 + 4947802324992 * k) = 8750098 + 4718592 * (332164 + 1048576 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b81_69,.of81_69,by decide +kernel,Row314FootRank.b81_69[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (1567355143186 + 4947802324992 * k) % 4718592 = 8750098 % 4718592
    omega
  · exact Or.inr ⟨(123980240818 + 391378894848 * k), Or.inl unit, edge⟩

private theorem funded3458 : Span 3458 := by
  apply coupon (d:=(62648969587792924100627104786,356526731314189519170947776512)) (h:=79) (cross:=false)
  · intro k
    change stock (62648969587792924100627104786+356526731314189519170947776512*k) = 2^30 * (62648969587792924100627104786+356526731314189519170947776512*k)
    rw [show 62648969587792924100627104786+356526731314189519170947776512*k=1567355143186+4947802324992*(12661979091473550+72057594037927936*k) by omega]
    exact carry7 (12661979091473550+72057594037927936*k)
  · decide +kernel


private theorem carry8 (k : ℕ) : stock (161709862635154 + 237494511599616 * k) = 2^30 * (161709862635154 + 237494511599616 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (3122925490 + 4586471424 * k) := by
    refine ⟨by omega,Row314JointOwnOne.tickets81_37,.btickets81_37,Row314JointOwnOne.tickets81_37[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(164 + 243 * k),?_⟩
    change (3122925490 + 4586471424 * k) = 27529138 + 18874368 * (164 + 243 * k)
    omega
  have edge : Row314CarrySix.Edge (3122925490 + 4586471424 * k) (161709862635154 + 237494511599616 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b243_234,Row314FootRank.b243_234[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(2787 + 4096 * k),?_,?_⟩
    · change (3122925490 + 4586471424 * k) = 2198962 + 1119744 * (2787 + 4096 * k)
      omega
    · change (161709862635154 + 237494511599616 * k) = 113865606802 + 57982058496 * (2787 + 4096 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b243_234,.of243_234,by decide +kernel,Row314FootRank.b243_234[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (161709862635154 + 237494511599616 * k) % 57982058496 = 113865606802 % 57982058496
    omega
  · exact Or.inr ⟨(3122925490 + 4586471424 * k), Or.inl unit, edge⟩

private theorem funded815 : Span 815 := by
  apply coupon (d:=(709207785479348211318587606674,17113283103081096920205493272576)) (h:=83) (cross:=false)
  · intro k
    change stock (709207785479348211318587606674+17113283103081096920205493272576*k) = 2^30 * (709207785479348211318587606674+17113283103081096920205493272576*k)
    rw [show 709207785479348211318587606674+17113283103081096920205493272576*k=161709862635154+237494511599616*(2986207052544345+72057594037927936*k) by omega]
    exact carry8 (2986207052544345+72057594037927936*k)
  · decide +kernel


private theorem carry9 (k : ℕ) : stock (116812776466 + 309237645312 * k) = 2^30 * (116812776466 + 309237645312 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (9240073138 + 24461180928 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace243_145,.breplace243_145,Row314IndependentOwnOne.replace243_145[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(28 + 81 * k),?_⟩
    change (9240073138 + 24461180928 * k) = 784356274 + 301989888 * (28 + 81 * k)
    omega
  have edge : Row314CarrySix.Edge (9240073138 + 24461180928 * k) (116812776466 + 309237645312 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b81_69,Row314FootRank.b81_69[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(24754 + 65536 * k),?_,?_⟩
    · change (9240073138 + 24461180928 * k) = 692146 + 373248 * (24754 + 65536 * k)
      omega
    · change (116812776466 + 309237645312 * k) = 8750098 + 4718592 * (24754 + 65536 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b81_69,.of81_69,by decide +kernel,Row314FootRank.b81_69[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (116812776466 + 309237645312 * k) % 4718592 = 8750098 % 4718592
    omega
  · exact Or.inr ⟨(9240073138 + 24461180928 * k), Or.inl unit, edge⟩

private theorem funded8618 : Span 8618 := by
  apply coupon (d:=(9757143226317590192027173906,22282920707136844948184236032)) (h:=75) (cross:=false)
  · intro k
    change stock (9757143226317590192027173906+22282920707136844948184236032*k) = 2^30 * (9757143226317590192027173906+22282920707136844948184236032*k)
    rw [show 9757143226317590192027173906+22282920707136844948184236032*k=116812776466+309237645312*(31552249133423870+72057594037927936*k) by omega]
    exact carry9 (31552249133423870+72057594037927936*k)
  · decide +kernel


private theorem carry10 (k : ℕ) : stock (64849847142034 + 178120883699712 * k) = 2^30 * (64849847142034 + 178120883699712 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (35623084978 + 97844723712 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace243_119,.breplace243_119,Row314IndependentOwnOne.replace243_119[1]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(28 + 81 * k),?_⟩
    change (35623084978 + 97844723712 * k) = 1800217522 + 1207959552 * (28 + 81 * k)
    omega
  have edge : Row314CarrySix.Edge (35623084978 + 97844723712 * k) (64849847142034 + 178120883699712 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b81_64,Row314FootRank.b81_64[11]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(95439 + 262144 * k),?_,?_⟩
    · change (35623084978 + 97844723712 * k) = 669106 + 373248 * (95439 + 262144 * k)
      omega
    · change (64849847142034 + 178120883699712 * k) = 1218070162 + 679477248 * (95439 + 262144 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b81_64,.of81_64,by decide +kernel,Row314FootRank.b81_64[11]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (64849847142034 + 178120883699712 * k) % 679477248 = 1218070162 % 679477248
    omega
  · exact Or.inr ⟨(35623084978 + 97844723712 * k), Or.inl unit, edge⟩

private theorem funded12054 : Span 12054 := by
  apply coupon (d:=(7860673892589485563541123122834,12834962327310822690154119954432)) (h:=81) (cross:=false)
  · intro k
    change stock (7860673892589485563541123122834+12834962327310822690154119954432*k) = 2^30 * (7860673892589485563541123122834+12834962327310822690154119954432*k)
    rw [show 7860673892589485563541123122834+12834962327310822690154119954432*k=64849847142034+178120883699712*(44131118874536525+72057594037927936*k) by omega]
    exact carry10 (44131118874536525+72057594037927936*k)
  · decide +kernel


private theorem carry11 (k : ℕ) : stock (68376121023250 + 316659348799488 * k) = 2^30 * (68376121023250 + 316659348799488 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (21127570354 + 97844723712 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace243_119,.breplace243_119,Row314IndependentOwnOne.replace243_119[1]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(16 + 81 * k),?_⟩
    change (21127570354 + 97844723712 * k) = 1800217522 + 1207959552 * (16 + 81 * k)
    omega
  have edge : Row314CarrySix.Edge (21127570354 + 97844723712 * k) (68376121023250 + 316659348799488 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b81_52,Row314FootRank.b81_52[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(56603 + 262144 * k),?_,?_⟩
    · change (21127570354 + 97844723712 * k) = 613810 + 373248 * (56603 + 262144 * k)
      omega
    · change (68376121023250 + 316659348799488 * k) = 1986501394 + 1207959552 * (56603 + 262144 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b81_52,.of81_52,by decide +kernel,Row314FootRank.b81_52[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (68376121023250 + 316659348799488 * k) % 1207959552 = 1986501394 % 1207959552
    omega
  · exact Or.inr ⟨(21127570354 + 97844723712 * k), Or.inl unit, edge⟩

private theorem funded11325 : Span 11325 := by
  apply coupon (d:=(13129430964451376956408638970642,22817710804108129226940657696768)) (h:=85) (cross:=false)
  · intro k
    change stock (13129430964451376956408638970642+22817710804108129226940657696768*k) = 2^30 * (13129430964451376956408638970642+22817710804108129226940657696768*k)
    rw [show 13129430964451376956408638970642+22817710804108129226940657696768*k=68376121023250+316659348799488*(41462319095354009+72057594037927936*k) by omega]
    exact carry11 (41462319095354009+72057594037927936*k)
  · decide +kernel


private theorem carry12 (k : ℕ) : stock (1235122438546 + 1391569403904 * k) = 2^30 * (1235122438546 + 1391569403904 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (2035419058 + 2293235712 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace243_217,.breplace243_217,Row314IndependentOwnOne.replace243_217[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(70 + 81 * k),?_⟩
    change (2035419058 + 2293235712 * k) = 53610418 + 28311552 * (70 + 81 * k)
    omega
  have edge : Row314CarrySix.Edge (2035419058 + 2293235712 * k) (1235122438546 + 1391569403904 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b243_183,Row314FootRank.b243_183[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(1816 + 2048 * k),?_,?_⟩
    · change (2035419058 + 2293235712 * k) = 1963954 + 1119744 * (1816 + 2048 * k)
      omega
    · change (1235122438546 + 1391569403904 * k) = 1191756178 + 679477248 * (1816 + 2048 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b243_183,.of243_183,by decide +kernel,Row314FootRank.b243_183[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (1235122438546 + 1391569403904 * k) % 679477248 = 1191756178 % 679477248
    omega
  · exact Or.inr ⟨(2035419058 + 2293235712 * k), Or.inl unit, edge⟩

private theorem funded2561 : Span 2561 := by
  apply coupon (d:=(13050342798463936419414458770,100273143182115802266829062144)) (h:=74) (cross:=false)
  · intro k
    change stock (13050342798463936419414458770+100273143182115802266829062144*k) = 2^30 * (13050342798463936419414458770+100273143182115802266829062144*k)
    rw [show 13050342798463936419414458770+100273143182115802266829062144*k=1235122438546+1391569403904*(9378147264413581+72057594037927936*k) by omega]
    exact carry12 (9378147264413581+72057594037927936*k)
  · decide +kernel


private theorem carry13 (k : ℕ) : stock (819803709586 + 1236950581248 * k) = 2^30 * (819803709586 + 1236950581248 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (4559607730 + 6879707136 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace243_166,.breplace243_166,Row314IndependentOwnOne.replace243_166[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(52 + 81 * k),?_⟩
    change (4559607730 + 6879707136 * k) = 143005618 + 84934656 * (52 + 81 * k)
    omega
  have edge : Row314CarrySix.Edge (4559607730 + 6879707136 * k) (819803709586 + 1236950581248 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b729_245,Row314FootRank.b729_245[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(1356 + 2048 * k),?_,?_⟩
    · change (4559607730 + 6879707136 * k) = 4489138 + 3359232 * (1356 + 2048 * k)
      omega
    · change (819803709586 + 1236950581248 * k) = 807133330 + 603979776 * (1356 + 2048 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b729_245,.of729_245,by decide +kernel,Row314FootRank.b729_245[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (819803709586 + 1236950581248 * k) % 603979776 = 807133330 % 603979776
    omega
  · exact Or.inr ⟨(4559607730 + 6879707136 * k), Or.inl unit, edge⟩

private theorem funded13058 : Span 13058 := by
  apply coupon (d:=(59134485203128937523671982226,89131682828547379792736944128)) (h:=77) (cross:=true)
  · intro k
    change stock (59134485203128937523671982226+89131682828547379792736944128*k) = 2^30 * (59134485203128937523671982226+89131682828547379792736944128*k)
    rw [show 59134485203128937523671982226+89131682828547379792736944128*k=819803709586+1236950581248*(47806667541613680+72057594037927936*k) by omega]
    exact carry13 (47806667541613680+72057594037927936*k)
  · decide +kernel


private theorem carry14 (k : ℕ) : stock (243030501010 + 347892350976 * k) = 2^30 * (243030501010 + 347892350976 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (136704656818 + 195689447424 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace243_142,.breplace243_142,Row314IndependentOwnOne.replace243_142[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(55 + 81 * k),?_⟩
    change (136704656818 + 195689447424 * k) = 3829106098 + 2415919104 * (55 + 81 * k)
    omega
  have edge : Row314CarrySix.Edge (136704656818 + 195689447424 * k) (243030501010 + 347892350976 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b81_73,Row314FootRank.b81_73[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(366255 + 524288 * k),?_,?_⟩
    · change (136704656818 + 195689447424 * k) = 710578 + 373248 * (366255 + 524288 * k)
      omega
    · change (243030501010 + 347892350976 * k) = 1263250 + 663552 * (366255 + 524288 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b81_73,.of81_73,by decide +kernel,Row314FootRank.b81_73[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (243030501010 + 347892350976 * k) % 663552 = 1263250 % 663552
    omega
  · exact Or.inr ⟨(136704656818 + 195689447424 * k), Or.inl unit, edge⟩

private theorem funded6248 : Span 6248 := by
  apply coupon (d:=(7958352083201577801924683410,25068285795528950566707265536)) (h:=72) (cross:=false)
  · intro k
    change stock (7958352083201577801924683410+25068285795528950566707265536*k) = 2^30 * (7958352083201577801924683410+25068285795528950566707265536*k)
    rw [show 7958352083201577801924683410+25068285795528950566707265536*k=243030501010+347892350976*(22875904172295525+72057594037927936*k) by omega]
    exact carry14 (22875904172295525+72057594037927936*k)
  · decide +kernel


private theorem carry15 (k : ℕ) : stock (57367212562 + 309237645312 * k) = 2^30 * (57367212562 + 309237645312 * k) := by
  have unit : Row314TwoFamilyIndependentOne.SixDonor (6806754226 + 36691771392 * k) := by
    refine ⟨by omega,Row314IndependentOwnOne.replace729_488,.breplace729_488,Row314IndependentOwnOne.replace729_488[9]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(0 + 9 * k),?_⟩
    change (6806754226 + 36691771392 * k) = 6806754226 + 4076863488 * (0 + 9 * k)
    omega
  have edge : Row314CarrySix.Edge (6806754226 + 36691771392 * k) (57367212562 + 309237645312 * k) := by
    refine ⟨_,_,Row314CarrySix.Book.b243_206,Row314FootRank.b243_206[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),(6077 + 32768 * k),?_,?_⟩
    · change (6806754226 + 36691771392 * k) = 2069938 + 1119744 * (6077 + 32768 * k)
      omega
    · change (57367212562 + 309237645312 * k) = 17445394 + 9437184 * (6077 + 32768 * k)
      omega
  apply carry_price (by omega)
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by omega,Row314FootRank.b243_206,.of243_206,by decide +kernel,Row314FootRank.b243_206[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (57367212562 + 309237645312 * k) % 9437184 = 17445394 % 9437184
    omega
  · exact Or.inr ⟨(6806754226 + 36691771392 * k), Or.inl unit, edge⟩

private theorem funded16073 : Span 16073 := by
  apply coupon (d:=(582299891675560525266893287954,713053462628379038341895553024)) (h:=80) (cross:=false)
  · intro k
    change stock (582299891675560525266893287954+713053462628379038341895553024*k) = 2^30 * (582299891675560525266893287954+713053462628379038341895553024*k)
    rw [show 582299891675560525266893287954+713053462628379038341895553024*k=57367212562+309237645312*(1883017480255546091+2305843009213693952*k) by omega]
    exact carry15 (1883017480255546091+2305843009213693952*k)
  · decide +kernel

abbrev residues : List ℕ := [815, 2030, 2561, 3458, 6248, 7325, 8435, 8618, 8957, 11325, 12054, 12659, 13058, 16073, 16367, 16926]

theorem funded {r : ℕ} (member : r ∈ residues) : Span r := by
  simp [residues] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact funded815
  · exact funded2030
  · exact funded2561
  · exact funded3458
  · exact funded6248
  · exact funded7325
  · exact funded8435
  · exact funded8618
  · exact funded8957
  · exact funded11325
  · exact funded12054
  · exact funded12659
  · exact funded13058
  · exact funded16073
  · exact funded16367
  · exact funded16926

abbrev sourceIndex (t : ℕ) := 367976+524288*t
abbrev tubeIndex (t : ℕ) := 321148848+1162261467*sourceIndex t
abbrev buyer (t : ℕ) := 82+576*(14923+16384*tubeIndex t)
abbrev base : ℕ := 4036138705162619529490
abbrev degree (t : ℕ) := base+Row314CofactorCharge.stride 39 21*t

theorem original {r : ℕ} (member : r ∈ residues) (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ u, P u ↔ P (shortcutStep u))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (r+19683*k))) :
    ThreeLowPairRank.Q P (buyer (r+19683*k)) := by
  apply Row314RunOneSourceOriginalClient.consume (tubeIndex (r+19683*k)) _ inv prior
  intro h v at_source marked
  have hv : v=sourceIndex (r+19683*k) := by dsimp [tubeIndex] at marked; omega
  subst v
  have hs : 273737926450+990677827584*sourceIndex (r+19683*k)=val native (r+19683*k) := by
    dsimp [sourceIndex,val,native]; omega
  rw [hs] at at_source
  apply Row314RunOneSourceOriginalClient.funded_of_witness at_source _ (funded member k)
  rw [←hs]; exact Row314RunOneSourceOriginalClient.selected_stock _

theorem selected_original (t : ℕ) {P : ℕ → Prop} (inv : ∀ u, P u ↔ P (shortcutStep u))
    (read : ∃ r ∈ residues, Row314CofactorCharge.reading base 39 21 r 0 9 (degree t))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (degree t)) : ThreeLowPairRank.Q P (degree t) := by
  obtain ⟨r,member,read⟩ := read
  obtain ⟨k,rt⟩ := (Row314CofactorCharge.decode base 39 21 t r 0 9).mp read
  change t = r+19683*k at rt
  subst t
  have h : degree (r+19683*k)=buyer (r+19683*k) := by
    dsimp [degree,base,Row314CofactorCharge.stride,buyer,tubeIndex,sourceIndex]; ring
  rw [h] at prior ⊢
  exact original member k inv prior

#print axioms funded
#print axioms original
#print axioms selected_original
end
end CollatzConjecture.Row314EarlierClockSixteen
