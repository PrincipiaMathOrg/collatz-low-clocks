import Collatz.Community.Ledger.Row314Cell27AtMiddle
import Collatz.Community.Ledger.Row314CarrySixCatalog
import Collatz.Community.Ledger.Row314ChooseSix
import Collatz.Community.Ledger.Row314SixWithoutFive

/-! # Kept/Explicit witnesses for the 14 non-vacuous three-Floor progressions

Witnesses from the exact computation in note n-366fc9b644 (think-b56535d8ca5e):
for 13 caller progressions `B(z)=B0+2^a*3^8*z` of `Row314ThreeFloorCut.book`,
`Row314MiddleFootprints.Explicit ((B(z)-82)/288)` for every `z`, and for
book3 idx30 for every `z` with `z%3=0`. Each proof follows
`Row314Cell27AtMiddle.kept/explicit_location`: a Foot gate gives `Keep`, and a
physical companion-six buyer (Earlier via a CheapSix ticket, or via
not-Selected) gives `SixDonor`, hence not `Allowed`, hence not `Promoted`;
residue guards give nonspecial, not Six, and not Checked.
-/

namespace CollatzConjecture.Row314ThreeFloorExplicit14
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314TwoFamilyIndependentFootprints (CheapSix Checked)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion

set_option maxRecDepth 70000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 4096

/-- Generic step: Foot plus a SixDonor buyer makes a companion-five index Explicit. -/
theorem explicit_of {h B : ℕ} (hB : B = 82+288*h) (h8 : h%8=7)
    (mask : h%32768≠20871) (six : ¬Row314CompSixCuts.Six h)
    (checked : ¬Checked h) (foot : Row314FootRank.Foot B)
    (donor : Row314MiddleFootprints.SixDonor B) :
    Row314MiddleFootprints.Explicit h := by
  refine ⟨Or.inr ⟨h8, ?_⟩, mask, six, checked⟩
  change Row314MiddleFootprints.Kept (82+288*h)
  rw [←hB]
  exact ⟨Row314JointPrice.keep_of_foot foot,
    fun pr => pr.2.2.2.2 (Or.inl donor)⟩

/-- book1 idx15: Explicit on the whole progression. -/
theorem explicit_book1_idx15 (z : ℕ) :
    Row314MiddleFootprints.Explicit ((22331891382533938+(2^529*3^8)*z-82)/288) := by
  have hform : (22331891382533938+(2^529*3^8)*z-82)/288 = 77541289522687+(2^524*3^6)*z := by
    have e : 22331891382533938+(2^529*3^8)*z-82 = 288*(77541289522687+(2^524*3^6)*z) := by norm_num; omega
    rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hform]
  have hB : (22331891382533938+(2^529*3^8)*z) = 82+288*(77541289522687+(2^524*3^6)*z) := by norm_num; omega
  apply explicit_of hB
  · exact mod_val ⟨77541289522687,(2^524*3^6)⟩ z _ _ (by decide) (by decide +kernel)
  · have hm : (77541289522687+(2^524*3^6)*z)%32768 = 30207 :=
      mod_val ⟨77541289522687,(2^524*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    omega
  · have hm : (77541289522687+(2^524*3^6)*z)%663552 = 243199 :=
      mod_val ⟨77541289522687,(2^524*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rintro ⟨t, h|h|h|h|h|h⟩ <;> omega
  · rintro (cheap|splice|inside|⟨v,shape,found⟩)
    · have even := cheap_even cheap
      have odd : (77541289522687+(2^524*3^6)*z)%2=1 :=
        mod_val ⟨77541289522687,(2^524*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := splice_even splice
      have odd : (77541289522687+(2^524*3^6)*z)%2=1 :=
        mod_val ⟨77541289522687,(2^524*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := interior_even inside
      have odd : (77541289522687+(2^524*3^6)*z)%2=1 :=
        mod_val ⟨77541289522687,(2^524*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    have phase : v = 9692661190335+(2^521*3^6)*z := by omega
    have residue : v%6115295232 = 6033542847 := by
      rw [phase]
      exact mod_val ⟨9692661190335,(2^521*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rcases found with (direct|more)|virtual
    · cases direct <;> omega
    · cases more <;> omega
    · cases virtual <;> omega
  · have mem : (⟨⟨43570741042,28991029248⟩,30,false⟩ : Gate) ∈ Row314FootRank.b243_122 :=
      List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
    have e : (22331891382533938+(2^529*3^8)*z) = value (⟨⟨43570741042,28991029248⟩,30,false⟩ : Gate).form (770302+(2^499*3^5)*z) := by
      change 22331891382533938+(2^529*3^8)*z = 43570741042+28991029248*(770302+(2^499*3^5)*z)
      norm_num; omega
    rw [e]
    exact Row314FootRank.in_foot .of243_122 mem _
  · refine ⟨862542725554+(2^508*3^12)*z, ?_, ?_⟩
    · apply Or.inr
      have ueq : (862542725554+(2^508*3^12)*z-946)/4608 = 187183751+(2^499*3^10)*z := by
        have e : 862542725554+(2^508*3^12)*z-946 = 4608*(187183751+(2^499*3^10)*z) := by norm_num; omega
        rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [ueq]
      have residue : (187183751+(2^499*3^10)*z)%59049 = 57470 :=
        mod_val ⟨187183751,(2^499*3^10)⟩ z _ _ (by decide) (by decide +kernel)
      have key : ∀ u : ℕ, u%59049 = 57470 → ¬Row314SixWithoutFive.Selected u := by
        intro u hu sel
        cases sel <;> rename_i part <;> cases part <;> omega
      exact key _ residue
    · refine ⟨⟨1682866,1119744⟩, _, .b243_122, ⟨⟨43570741042,28991029248⟩,30,false⟩, ?_, 770302+(2^499*3^5)*z, ?_, ?_⟩
      · exact List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
      · change 862542725554+(2^508*3^12)*z = 1682866+1119744*(770302+(2^499*3^5)*z)
        norm_num; omega
      · change 22331891382533938+(2^529*3^8)*z = 43570741042+28991029248*(770302+(2^499*3^5)*z)
        norm_num; omega

/-- book1 idx23: Explicit on the whole progression. -/
theorem explicit_book1_idx23 (z : ℕ) :
    Row314MiddleFootprints.Explicit ((27041662782853426+(2^542*3^8)*z-82)/288) := by
  have hform : (27041662782853426+(2^542*3^8)*z-82)/288 = 93894662440463+(2^537*3^6)*z := by
    have e : 27041662782853426+(2^542*3^8)*z-82 = 288*(93894662440463+(2^537*3^6)*z) := by norm_num; omega
    rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hform]
  have hB : (27041662782853426+(2^542*3^8)*z) = 82+288*(93894662440463+(2^537*3^6)*z) := by norm_num; omega
  apply explicit_of hB
  · exact mod_val ⟨93894662440463,(2^537*3^6)⟩ z _ _ (by decide) (by decide +kernel)
  · have hm : (93894662440463+(2^537*3^6)*z)%32768 = 17935 :=
      mod_val ⟨93894662440463,(2^537*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    omega
  · have hm : (93894662440463+(2^537*3^6)*z)%663552 = 83471 :=
      mod_val ⟨93894662440463,(2^537*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rintro ⟨t, h|h|h|h|h|h⟩ <;> omega
  · rintro (cheap|splice|inside|⟨v,shape,found⟩)
    · have even := cheap_even cheap
      have odd : (93894662440463+(2^537*3^6)*z)%2=1 :=
        mod_val ⟨93894662440463,(2^537*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := splice_even splice
      have odd : (93894662440463+(2^537*3^6)*z)%2=1 :=
        mod_val ⟨93894662440463,(2^537*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := interior_even inside
      have odd : (93894662440463+(2^537*3^6)*z)%2=1 :=
        mod_val ⟨93894662440463,(2^537*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    have phase : v = 11736832805057+(2^534*3^6)*z := by omega
    have residue : v%6115295232 = 1581254849 := by
      rw [phase]
      exact mod_val ⟨11736832805057,(2^534*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rcases found with (direct|more)|virtual
    · cases direct <;> omega
    · cases more <;> omega
    · cases virtual <;> omega
  · have mem : (⟨⟨10725806386,6115295232⟩,23,true⟩ : Gate) ∈ Row314FootRank.b243_183 :=
      List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
    have e : (27041662782853426+(2^542*3^8)*z) = value (⟨⟨10725806386,6115295232⟩,23,true⟩ : Gate).form (4421970+(2^519*3^2)*z) := by
      change 27041662782853426+(2^542*3^8)*z = 10725806386+6115295232*(4421970+(2^519*3^2)*z)
      norm_num; omega
    rw [e]
    exact Row314FootRank.in_foot .of243_183 mem _
  · refine ⟨4951476339634+(2^528*3^9)*z, ?_, ?_⟩
    · apply Or.inr
      have ueq : (4951476339634+(2^528*3^9)*z-946)/4608 = 1074539136+(2^519*3^7)*z := by
        have e : 4951476339634+(2^528*3^9)*z-946 = 4608*(1074539136+(2^519*3^7)*z) := by norm_num; omega
        rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [ueq]
      have residue : (1074539136+(2^519*3^7)*z)%2187 = 426 :=
        mod_val ⟨1074539136,(2^519*3^7)⟩ z _ _ (by decide) (by decide +kernel)
      have key : ∀ u : ℕ, u%2187 = 426 → ¬Row314SixWithoutFive.Selected u := by
        intro u hu sel
        cases sel <;> rename_i part <;> cases part <;> omega
      exact key _ residue
    · refine ⟨⟨1963954,1119744⟩, _, .b243_183, ⟨⟨10725806386,6115295232⟩,23,true⟩, ?_, 4421970+(2^519*3^2)*z, ?_, ?_⟩
      · exact List.mem_iff_getElem.mpr ⟨6, by decide, rfl⟩
      · change 4951476339634+(2^528*3^9)*z = 1963954+1119744*(4421970+(2^519*3^2)*z)
        norm_num; omega
      · change 27041662782853426+(2^542*3^8)*z = 10725806386+6115295232*(4421970+(2^519*3^2)*z)
        norm_num; omega

/-- book2 idx8: Explicit on the whole progression. -/
theorem explicit_book2_idx8 (z : ℕ) :
    Row314MiddleFootprints.Explicit ((27193570311923506+(2^580*3^8)*z-82)/288) := by
  have hform : (27193570311923506+(2^580*3^8)*z-82)/288 = 94422119138623+(2^575*3^6)*z := by
    have e : 27193570311923506+(2^580*3^8)*z-82 = 288*(94422119138623+(2^575*3^6)*z) := by norm_num; omega
    rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hform]
  have hB : (27193570311923506+(2^580*3^8)*z) = 82+288*(94422119138623+(2^575*3^6)*z) := by norm_num; omega
  apply explicit_of hB
  · exact mod_val ⟨94422119138623,(2^575*3^6)⟩ z _ _ (by decide) (by decide +kernel)
  · have hm : (94422119138623+(2^575*3^6)*z)%32768 = 17727 :=
      mod_val ⟨94422119138623,(2^575*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    omega
  · have hm : (94422119138623+(2^575*3^6)*z)%663552 = 623935 :=
      mod_val ⟨94422119138623,(2^575*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rintro ⟨t, h|h|h|h|h|h⟩ <;> omega
  · rintro (cheap|splice|inside|⟨v,shape,found⟩)
    · have even := cheap_even cheap
      have odd : (94422119138623+(2^575*3^6)*z)%2=1 :=
        mod_val ⟨94422119138623,(2^575*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := splice_even splice
      have odd : (94422119138623+(2^575*3^6)*z)%2=1 :=
        mod_val ⟨94422119138623,(2^575*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := interior_even inside
      have odd : (94422119138623+(2^575*3^6)*z)%2=1 :=
        mod_val ⟨94422119138623,(2^575*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    have phase : v = 11802764892327+(2^572*3^6)*z := by omega
    have residue : v%6115295232 = 245094567 := by
      rw [phase]
      exact mod_val ⟨11802764892327,(2^572*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rcases found with (direct|more)|virtual
    · cases direct <;> omega
    · cases more <;> omega
    · cases virtual <;> omega
  · have mem : (⟨⟨165537586,113246208⟩,22,false⟩ : Gate) ∈ Row314FootRank.b243_112 :=
      List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
    have e : (27193570311923506+(2^580*3^8)*z) = value (⟨⟨165537586,113246208⟩,22,false⟩ : Gate).form (240127865+(2^558*3^5)*z) := by
      change 27193570311923506+(2^580*3^8)*z = 165537586+113246208*(240127865+(2^558*3^5)*z)
      norm_num; omega
    rw [e]
    exact Row314FootRank.in_foot .of243_112 mem _
  · refine ⟨268881737703346+(2^567*3^12)*z, ?_, ?_⟩
    · apply Or.inr
      have ueq : (268881737703346+(2^567*3^12)*z-946)/4608 = 58351071550+(2^558*3^10)*z := by
        have e : 268881737703346+(2^567*3^12)*z-946 = 4608*(58351071550+(2^558*3^10)*z) := by norm_num; omega
        rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [ueq]
      have residue : (58351071550+(2^558*3^10)*z)%59049 = 30730 :=
        mod_val ⟨58351071550,(2^558*3^10)⟩ z _ _ (by decide) (by decide +kernel)
      have key : ∀ u : ℕ, u%59049 = 30730 → ¬Row314SixWithoutFive.Selected u := by
        intro u hu sel
        cases sel <;> rename_i part <;> cases part <;> omega
      exact key _ residue
    · refine ⟨⟨1636786,1119744⟩, _, .b243_112, ⟨⟨165537586,113246208⟩,22,false⟩, ?_, 240127865+(2^558*3^5)*z, ?_, ?_⟩
      · exact List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
      · change 268881737703346+(2^567*3^12)*z = 1636786+1119744*(240127865+(2^558*3^5)*z)
        norm_num; omega
      · change 27193570311923506+(2^580*3^8)*z = 165537586+113246208*(240127865+(2^558*3^5)*z)
        norm_num; omega

/-- book2 idx12: Explicit on the whole progression. -/
theorem explicit_book2_idx12 (z : ℕ) :
    Row314MiddleFootprints.Explicit ((21637149308070706+(2^548*3^8)*z-82)/288) := by
  have hform : (21637149308070706+(2^548*3^8)*z-82)/288 = 75128990653023+(2^543*3^6)*z := by
    have e : 21637149308070706+(2^548*3^8)*z-82 = 288*(75128990653023+(2^543*3^6)*z) := by norm_num; omega
    rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hform]
  have hB : (21637149308070706+(2^548*3^8)*z) = 82+288*(75128990653023+(2^543*3^6)*z) := by norm_num; omega
  apply explicit_of hB
  · exact mod_val ⟨75128990653023,(2^543*3^6)⟩ z _ _ (by decide) (by decide +kernel)
  · have hm : (75128990653023+(2^543*3^6)*z)%32768 = 23135 :=
      mod_val ⟨75128990653023,(2^543*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    omega
  · have hm : (75128990653023+(2^543*3^6)*z)%663552 = 211551 :=
      mod_val ⟨75128990653023,(2^543*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rintro ⟨t, h|h|h|h|h|h⟩ <;> omega
  · rintro (cheap|splice|inside|⟨v,shape,found⟩)
    · have even := cheap_even cheap
      have odd : (75128990653023+(2^543*3^6)*z)%2=1 :=
        mod_val ⟨75128990653023,(2^543*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := splice_even splice
      have odd : (75128990653023+(2^543*3^6)*z)%2=1 :=
        mod_val ⟨75128990653023,(2^543*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := interior_even inside
      have odd : (75128990653023+(2^543*3^6)*z)%2=1 :=
        mod_val ⟨75128990653023,(2^543*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    have phase : v = 9391123831627+(2^540*3^6)*z := by omega
    have residue : v%6115295232 = 4145650507 := by
      rw [phase]
      exact mod_val ⟨9391123831627,(2^540*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rcases found with (direct|more)|virtual
    · cases direct <;> omega
    · cases more <;> omega
    · cases virtual <;> omega
  · have mem : (⟨⟨544582450,301989888⟩,25,false⟩ : Gate) ∈ Row314FootRank.b243_195 :=
      List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
    have e : (21637149308070706+(2^548*3^8)*z) = value (⟨⟨544582450,301989888⟩,25,false⟩ : Gate).form (71648587+(2^523*3^6)*z) := by
      change 21637149308070706+(2^548*3^8)*z = 544582450+301989888*(71648587+(2^523*3^6)*z)
      norm_num; omega
    rw [e]
    exact Row314FootRank.in_foot .of243_195 mem _
  · refine ⟨80228077420978+(2^532*3^13)*z, ?_, ?_⟩
    · apply Or.inr
      have ueq : (80228077420978+(2^532*3^13)*z-946)/4608 = 17410607079+(2^523*3^11)*z := by
        have e : 80228077420978+(2^532*3^13)*z-946 = 4608*(17410607079+(2^523*3^11)*z) := by norm_num; omega
        rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [ueq]
      have residue : (17410607079+(2^523*3^11)*z)%177147 = 68478 :=
        mod_val ⟨17410607079,(2^523*3^11)⟩ z _ _ (by decide) (by decide +kernel)
      have key : ∀ u : ℕ, u%177147 = 68478 → ¬Row314SixWithoutFive.Selected u := by
        intro u hu sel
        cases sel <;> rename_i part <;> cases part <;> omega
      exact key _ residue
    · refine ⟨⟨2019250,1119744⟩, _, .b243_195, ⟨⟨544582450,301989888⟩,25,false⟩, ?_, 71648587+(2^523*3^6)*z, ?_, ?_⟩
      · exact List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
      · change 80228077420978+(2^532*3^13)*z = 2019250+1119744*(71648587+(2^523*3^6)*z)
        norm_num; omega
      · change 21637149308070706+(2^548*3^8)*z = 544582450+301989888*(71648587+(2^523*3^6)*z)
        norm_num; omega

/-- book3 idx8: Explicit on the whole progression. -/
theorem explicit_book3_idx8 (z : ℕ) :
    Row314MiddleFootprints.Explicit ((27603447597476146+(2^588*3^8)*z-82)/288) := by
  have hform : (27603447597476146+(2^588*3^8)*z-82)/288 = 95845304157903+(2^583*3^6)*z := by
    have e : 27603447597476146+(2^588*3^8)*z-82 = 288*(95845304157903+(2^583*3^6)*z) := by norm_num; omega
    rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hform]
  have hB : (27603447597476146+(2^588*3^8)*z) = 82+288*(95845304157903+(2^583*3^6)*z) := by norm_num; omega
  apply explicit_of hB
  · exact mod_val ⟨95845304157903,(2^583*3^6)⟩ z _ _ (by decide) (by decide +kernel)
  · have hm : (95845304157903+(2^583*3^6)*z)%32768 = 18127 :=
      mod_val ⟨95845304157903,(2^583*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    omega
  · have hm : (95845304157903+(2^583*3^6)*z)%663552 = 640719 :=
      mod_val ⟨95845304157903,(2^583*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rintro ⟨t, h|h|h|h|h|h⟩ <;> omega
  · rintro (cheap|splice|inside|⟨v,shape,found⟩)
    · have even := cheap_even cheap
      have odd : (95845304157903+(2^583*3^6)*z)%2=1 :=
        mod_val ⟨95845304157903,(2^583*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := splice_even splice
      have odd : (95845304157903+(2^583*3^6)*z)%2=1 :=
        mod_val ⟨95845304157903,(2^583*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := interior_even inside
      have odd : (95845304157903+(2^583*3^6)*z)%2=1 :=
        mod_val ⟨95845304157903,(2^583*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    have phase : v = 11980663019737+(2^580*3^6)*z := by omega
    have residue : v%6115295232 = 799660249 := by
      rw [phase]
      exact mod_val ⟨11980663019737,(2^580*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rcases found with (direct|more)|virtual
    · cases direct <;> omega
    · cases more <;> omega
    · cases virtual <;> omega
  · have mem : (⟨⟨1842417215794,1761205026816⟩,28,false⟩ : Gate) ∈ Row314FootRank.b243_11 :=
      List.mem_iff_getElem.mpr ⟨16, by decide, rfl⟩
    have e : (27603447597476146+(2^588*3^8)*z) = value (⟨⟨1842417215794,1761205026816⟩,28,false⟩ : Gate).form (15672+(2^560*3^0)*z) := by
      change 27603447597476146+(2^588*3^8)*z = 1842417215794+1761205026816*(15672+(2^560*3^0)*z)
      norm_num; omega
    rw [e]
    exact Row314FootRank.in_foot .of243_11 mem _
  · refine ⟨17549799346+(2^569*3^7)*z, ?_, ?_⟩
    · apply Or.inr
      have ueq : (17549799346+(2^569*3^7)*z-946)/4608 = 3808550+(2^560*3^5)*z := by
        have e : 17549799346+(2^569*3^7)*z-946 = 4608*(3808550+(2^560*3^5)*z) := by norm_num; omega
        rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [ueq]
      have residue : (3808550+(2^560*3^5)*z)%243 = 11 :=
        mod_val ⟨3808550,(2^560*3^5)⟩ z _ _ (by decide) (by decide +kernel)
      have key : ∀ u : ℕ, u%243 = 11 → ¬Row314SixWithoutFive.Selected u := by
        intro u hu sel
        cases sel <;> rename_i part <;> cases part <;> omega
      exact key _ residue
    · refine ⟨⟨1171378,1119744⟩, _, .b243_11, ⟨⟨1842417215794,1761205026816⟩,28,false⟩, ?_, 15672+(2^560*3^0)*z, ?_, ?_⟩
      · exact List.mem_iff_getElem.mpr ⟨16, by decide, rfl⟩
      · change 17549799346+(2^569*3^7)*z = 1171378+1119744*(15672+(2^560*3^0)*z)
        norm_num; omega
      · change 27603447597476146+(2^588*3^8)*z = 1842417215794+1761205026816*(15672+(2^560*3^0)*z)
        norm_num; omega

/-- book3 idx21: Explicit on the whole progression. -/
theorem explicit_book3_idx21 (z : ℕ) :
    Row314MiddleFootprints.Explicit ((22903346464247602+(2^518*3^8)*z-82)/288) := by
  have hform : (22903346464247602+(2^518*3^8)*z-82)/288 = 79525508556415+(2^513*3^6)*z := by
    have e : 22903346464247602+(2^518*3^8)*z-82 = 288*(79525508556415+(2^513*3^6)*z) := by norm_num; omega
    rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hform]
  have hB : (22903346464247602+(2^518*3^8)*z) = 82+288*(79525508556415+(2^513*3^6)*z) := by norm_num; omega
  apply explicit_of hB
  · exact mod_val ⟨79525508556415,(2^513*3^6)⟩ z _ _ (by decide) (by decide +kernel)
  · have hm : (79525508556415+(2^513*3^6)*z)%32768 = 9855 :=
      mod_val ⟨79525508556415,(2^513*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    omega
  · have hm : (79525508556415+(2^513*3^6)*z)%663552 = 394879 :=
      mod_val ⟨79525508556415,(2^513*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rintro ⟨t, h|h|h|h|h|h⟩ <;> omega
  · rintro (cheap|splice|inside|⟨v,shape,found⟩)
    · have even := cheap_even cheap
      have odd : (79525508556415+(2^513*3^6)*z)%2=1 :=
        mod_val ⟨79525508556415,(2^513*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := splice_even splice
      have odd : (79525508556415+(2^513*3^6)*z)%2=1 :=
        mod_val ⟨79525508556415,(2^513*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := interior_even inside
      have odd : (79525508556415+(2^513*3^6)*z)%2=1 :=
        mod_val ⟨79525508556415,(2^513*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    have phase : v = 9940688569551+(2^510*3^6)*z := by omega
    have residue : v%6115295232 = 3333817551 := by
      rw [phase]
      exact mod_val ⟨9940688569551,(2^510*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rcases found with (direct|more)|virtual
    · cases direct <;> omega
    · cases more <;> omega
    · cases virtual <;> omega
  · have mem : (⟨⟨8156565298,4831838208⟩,29,false⟩ : Gate) ∈ Row314FootRank.b243_167 :=
      List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
    have e : (22903346464247602+(2^518*3^8)*z) = value (⟨⟨8156565298,4831838208⟩,29,false⟩ : Gate).form (4740088+(2^489*3^6)*z) := by
      change 22903346464247602+(2^518*3^8)*z = 8156565298+4831838208*(4740088+(2^489*3^6)*z)
      norm_num; omega
    rw [e]
    exact Row314FootRank.in_foot .of243_167 mem _
  · refine ⟨5307686987698+(2^498*3^13)*z, ?_, ?_⟩
    · apply Or.inr
      have ueq : (5307686987698+(2^498*3^13)*z-946)/4608 = 1151841794+(2^489*3^11)*z := by
        have e : 5307686987698+(2^498*3^13)*z-946 = 4608*(1151841794+(2^489*3^11)*z) := by norm_num; omega
        rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [ueq]
      have residue : (1151841794+(2^489*3^11)*z)%177147 = 32000 :=
        mod_val ⟨1151841794,(2^489*3^11)⟩ z _ _ (by decide) (by decide +kernel)
      have key : ∀ u : ℕ, u%177147 = 32000 → ¬Row314SixWithoutFive.Selected u := by
        intro u hu sel
        cases sel <;> rename_i part <;> cases part <;> omega
      exact key _ residue
    · refine ⟨⟨1890226,1119744⟩, _, .b243_167, ⟨⟨8156565298,4831838208⟩,29,false⟩, ?_, 4740088+(2^489*3^6)*z, ?_, ?_⟩
      · exact List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
      · change 5307686987698+(2^498*3^13)*z = 1890226+1119744*(4740088+(2^489*3^6)*z)
        norm_num; omega
      · change 22903346464247602+(2^518*3^8)*z = 8156565298+4831838208*(4740088+(2^489*3^6)*z)
        norm_num; omega

/-- book3 idx24: Explicit on the whole progression. -/
theorem explicit_book3_idx24 (z : ℕ) :
    Row314MiddleFootprints.Explicit ((21640415356848178+(2^491*3^8)*z-82)/288) := by
  have hform : (21640415356848178+(2^491*3^8)*z-82)/288 = 75140331100167+(2^486*3^6)*z := by
    have e : 21640415356848178+(2^491*3^8)*z-82 = 288*(75140331100167+(2^486*3^6)*z) := by norm_num; omega
    rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hform]
  have hB : (21640415356848178+(2^491*3^8)*z) = 82+288*(75140331100167+(2^486*3^6)*z) := by norm_num; omega
  apply explicit_of hB
  · exact mod_val ⟨75140331100167,(2^486*3^6)⟩ z _ _ (by decide) (by decide +kernel)
  · have hm : (75140331100167+(2^486*3^6)*z)%32768 = 22535 :=
      mod_val ⟨75140331100167,(2^486*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    omega
  · have hm : (75140331100167+(2^486*3^6)*z)%663552 = 555015 :=
      mod_val ⟨75140331100167,(2^486*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rintro ⟨t, h|h|h|h|h|h⟩ <;> omega
  · rintro (cheap|splice|inside|⟨v,shape,found⟩)
    · have even := cheap_even cheap
      have odd : (75140331100167+(2^486*3^6)*z)%2=1 :=
        mod_val ⟨75140331100167,(2^486*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := splice_even splice
      have odd : (75140331100167+(2^486*3^6)*z)%2=1 :=
        mod_val ⟨75140331100167,(2^486*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := interior_even inside
      have odd : (75140331100167+(2^486*3^6)*z)%2=1 :=
        mod_val ⟨75140331100167,(2^486*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    have phase : v = 9392541387520+(2^483*3^6)*z := by omega
    have residue : v%6115295232 = 5563206400 := by
      rw [phase]
      exact mod_val ⟨9392541387520,(2^483*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rcases found with (direct|more)|virtual
    · cases direct <;> omega
    · cases more <;> omega
    · cases virtual <;> omega
  · have mem : (⟨⟨5404559410,2717908992⟩,25,true⟩ : Gate) ∈ Row314FootRank.b243_240 :=
      List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
    have e : (21640415356848178+(2^491*3^8)*z) = value (⟨⟨5404559410,2717908992⟩,25,true⟩ : Gate).form (7962154+(2^466*3^4)*z) := by
      change 21640415356848178+(2^491*3^8)*z = 5404559410+2717908992*(7962154+(2^466*3^4)*z)
      norm_num; omega
    rw [e]
    exact Row314FootRank.in_foot .of243_240 mem _
  · refine ⟨8915576395186+(2^475*3^11)*z, ?_, ?_⟩
    · apply Or.inr
      have ueq : (8915576395186+(2^475*3^11)*z-946)/4608 = 1934803905+(2^466*3^9)*z := by
        have e : 8915576395186+(2^475*3^11)*z-946 = 4608*(1934803905+(2^466*3^9)*z) := by norm_num; omega
        rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [ueq]
      have residue : (1934803905+(2^466*3^9)*z)%19683 = 4371 :=
        mod_val ⟨1934803905,(2^466*3^9)⟩ z _ _ (by decide) (by decide +kernel)
      have key : ∀ u : ℕ, u%19683 = 4371 → ¬Row314SixWithoutFive.Selected u := by
        intro u hu sel
        cases sel <;> rename_i part <;> cases part <;> omega
      exact key _ residue
    · refine ⟨⟨2226610,1119744⟩, _, .b243_240, ⟨⟨5404559410,2717908992⟩,25,true⟩, ?_, 7962154+(2^466*3^4)*z, ?_, ?_⟩
      · exact List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
      · change 8915576395186+(2^475*3^11)*z = 2226610+1119744*(7962154+(2^466*3^4)*z)
        norm_num; omega
      · change 21640415356848178+(2^491*3^8)*z = 5404559410+2717908992*(7962154+(2^466*3^4)*z)
        norm_num; omega

/-- book3 idx27: Explicit on the whole progression. -/
theorem explicit_book3_idx27 (z : ℕ) :
    Row314MiddleFootprints.Explicit ((24913665292423474+(2^515*3^8)*z-82)/288) := by
  have hform : (24913665292423474+(2^515*3^8)*z-82)/288 = 86505782265359+(2^510*3^6)*z := by
    have e : 24913665292423474+(2^515*3^8)*z-82 = 288*(86505782265359+(2^510*3^6)*z) := by norm_num; omega
    rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hform]
  have hB : (24913665292423474+(2^515*3^8)*z) = 82+288*(86505782265359+(2^510*3^6)*z) := by norm_num; omega
  apply explicit_of hB
  · exact mod_val ⟨86505782265359,(2^510*3^6)⟩ z _ _ (by decide) (by decide +kernel)
  · have hm : (86505782265359+(2^510*3^6)*z)%32768 = 17935 :=
      mod_val ⟨86505782265359,(2^510*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    omega
  · have hm : (86505782265359+(2^510*3^6)*z)%663552 = 353807 :=
      mod_val ⟨86505782265359,(2^510*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rintro ⟨t, h|h|h|h|h|h⟩ <;> omega
  · rintro (cheap|splice|inside|⟨v,shape,found⟩)
    · have even := cheap_even cheap
      have odd : (86505782265359+(2^510*3^6)*z)%2=1 :=
        mod_val ⟨86505782265359,(2^510*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := splice_even splice
      have odd : (86505782265359+(2^510*3^6)*z)%2=1 :=
        mod_val ⟨86505782265359,(2^510*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := interior_even inside
      have odd : (86505782265359+(2^510*3^6)*z)%2=1 :=
        mod_val ⟨86505782265359,(2^510*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    have phase : v = 10813222783169+(2^507*3^6)*z := by omega
    have residue : v%6115295232 = 1380812993 := by
      rw [phase]
      exact mod_val ⟨10813222783169,(2^507*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rcases found with (direct|more)|virtual
    · cases direct <;> omega
    · cases more <;> omega
    · cases virtual <;> omega
  · have mem : (⟨⟨25900798258,18345885696⟩,23,true⟩ : Gate) ∈ Row314FootRank.b729_300 :=
      List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
    have e : (24913665292423474+(2^515*3^8)*z) = value (⟨⟨25900798258,18345885696⟩,23,true⟩ : Gate).form (1357996+(2^492*3^1)*z) := by
      change 24913665292423474+(2^515*3^8)*z = 25900798258+18345885696*(1357996+(2^492*3^1)*z)
      norm_num; omega
    rw [e]
    exact Row314FootRank.in_foot .of729_300 mem _
  · refine ⟨4561828361650+(2^501*3^9)*z, ?_, ?_⟩
    · apply Or.inr
      have ueq : (4561828361650+(2^501*3^9)*z-946)/4608 = 989980113+(2^492*3^7)*z := by
        have e : 4561828361650+(2^501*3^9)*z-946 = 4608*(989980113+(2^492*3^7)*z) := by norm_num; omega
        rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [ueq]
      have residue : (989980113+(2^492*3^7)*z)%2187 = 1758 :=
        mod_val ⟨989980113,(2^492*3^7)⟩ z _ _ (by decide) (by decide +kernel)
      have key : ∀ u : ℕ, u%2187 = 1758 → ¬Row314SixWithoutFive.Selected u := by
        intro u hu sel
        cases sel <;> rename_i part <;> cases part <;> omega
      exact key _ residue
    · refine ⟨⟨4742578,3359232⟩, _, .b729_300, ⟨⟨25900798258,18345885696⟩,23,true⟩, ?_, 1357996+(2^492*3^1)*z, ?_, ?_⟩
      · exact List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
      · change 4561828361650+(2^501*3^9)*z = 4742578+3359232*(1357996+(2^492*3^1)*z)
        norm_num; omega
      · change 24913665292423474+(2^515*3^8)*z = 25900798258+18345885696*(1357996+(2^492*3^1)*z)
        norm_num; omega

/-- book3 idx30: Explicit on the whole progression (z%3=0). -/
theorem explicit_book3_idx30 (z : ℕ) (hz : z%3=0) :
    Row314MiddleFootprints.Explicit ((34630399416084274+(2^658*3^8)*z-82)/288) := by
  obtain ⟨w, rfl⟩ : ∃ w, z = 3*w := ⟨z/3, by omega⟩
  have hform : (34630399416084274+(2^658*3^8)*(3*w)-82)/288 = 120244442416959+(2^653*3^7)*w := by
    have e : 34630399416084274+(2^658*3^8)*(3*w)-82 = 288*(120244442416959+(2^653*3^7)*w) := by norm_num; omega
    rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hform]
  have hB : (34630399416084274+(2^658*3^9)*w) = 82+288*(120244442416959+(2^653*3^7)*w) := by norm_num; omega
  apply explicit_of hB
  · exact mod_val ⟨120244442416959,(2^653*3^7)⟩ w _ _ (by decide) (by decide +kernel)
  · have hm : (120244442416959+(2^653*3^7)*w)%32768 = 18239 :=
      mod_val ⟨120244442416959,(2^653*3^7)⟩ w _ _ (by decide) (by decide +kernel)
    omega
  · have hm : (120244442416959+(2^653*3^7)*w)%663552 = 83775 :=
      mod_val ⟨120244442416959,(2^653*3^7)⟩ w _ _ (by decide) (by decide +kernel)
    rintro ⟨t, h|h|h|h|h|h⟩ <;> omega
  · rintro (cheap|splice|inside|⟨v,shape,found⟩)
    · have even := cheap_even cheap
      have odd : (120244442416959+(2^653*3^7)*w)%2=1 :=
        mod_val ⟨120244442416959,(2^653*3^7)⟩ w _ _ (by decide) (by decide +kernel)
      omega
    · have even := splice_even splice
      have odd : (120244442416959+(2^653*3^7)*w)%2=1 :=
        mod_val ⟨120244442416959,(2^653*3^7)⟩ w _ _ (by decide) (by decide +kernel)
      omega
    · have even := interior_even inside
      have odd : (120244442416959+(2^653*3^7)*w)%2=1 :=
        mod_val ⟨120244442416959,(2^653*3^7)⟩ w _ _ (by decide) (by decide +kernel)
      omega
    have phase : v = 15030555302119+(2^650*3^7)*w := by omega
    have residue : v%6115295232 = 5274917095 := by
      rw [phase]
      exact mod_val ⟨15030555302119,(2^650*3^7)⟩ w _ _ (by decide) (by decide +kernel)
    rcases found with (direct|more)|virtual
    · cases direct <;> omega
    · cases more <;> omega
    · cases virtual <;> omega
  · have mem : (⟨⟨595501000498,330225942528⟩,24,true⟩ : Gate) ∈ Row314FootRank.b243_195 :=
      List.mem_iff_getElem.mpr ⟨20, by decide, rfl⟩
    have e : (34630399416084274+(2^658*3^9)*w) = value (⟨⟨595501000498,330225942528⟩,24,true⟩ : Gate).form (104867+(2^634*3^0)*w) := by
      change 34630399416084274+(2^658*3^9)*w = 595501000498+330225942528*(104867+(2^634*3^0)*w)
      norm_num; omega
    rw [e]
    exact Row314FootRank.in_foot .of243_195 mem _
  · refine ⟨117426213298+(2^643*3^7)*w, ?_, ?_⟩
    · apply Or.inr
      have ueq : (117426213298+(2^643*3^7)*w-946)/4608 = 25483119+(2^634*3^5)*w := by
        have e : 117426213298+(2^643*3^7)*w-946 = 4608*(25483119+(2^634*3^5)*w) := by norm_num; omega
        rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [ueq]
      have residue : (25483119+(2^634*3^5)*w)%243 = 195 :=
        mod_val ⟨25483119,(2^634*3^5)⟩ w _ _ (by decide) (by decide +kernel)
      have key : ∀ u : ℕ, u%243 = 195 → ¬Row314SixWithoutFive.Selected u := by
        intro u hu sel
        cases sel <;> rename_i part <;> cases part <;> omega
      exact key _ residue
    · refine ⟨⟨2019250,1119744⟩, _, .b243_195, ⟨⟨595501000498,330225942528⟩,24,true⟩, ?_, 104867+(2^634*3^0)*w, ?_, ?_⟩
      · exact List.mem_iff_getElem.mpr ⟨20, by decide, rfl⟩
      · change 117426213298+(2^643*3^7)*w = 2019250+1119744*(104867+(2^634*3^0)*w)
        norm_num; omega
      · change 34630399416084274+(2^658*3^9)*w = 595501000498+330225942528*(104867+(2^634*3^0)*w)
        norm_num; omega

/-- book3 idx32: Explicit on the whole progression. -/
theorem explicit_book3_idx32 (z : ℕ) :
    Row314MiddleFootprints.Explicit ((34514528067813682+(2^601*3^8)*z-82)/288) := by
  have hform : (34514528067813682+(2^601*3^8)*z-82)/288 = 119842111346575+(2^596*3^6)*z := by
    have e : 34514528067813682+(2^601*3^8)*z-82 = 288*(119842111346575+(2^596*3^6)*z) := by norm_num; omega
    rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hform]
  have hB : (34514528067813682+(2^601*3^8)*z) = 82+288*(119842111346575+(2^596*3^6)*z) := by norm_num; omega
  apply explicit_of hB
  · exact mod_val ⟨119842111346575,(2^596*3^6)⟩ z _ _ (by decide) (by decide +kernel)
  · have hm : (119842111346575+(2^596*3^6)*z)%32768 = 22415 :=
      mod_val ⟨119842111346575,(2^596*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    omega
  · have hm : (119842111346575+(2^596*3^6)*z)%663552 = 497551 :=
      mod_val ⟨119842111346575,(2^596*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rintro ⟨t, h|h|h|h|h|h⟩ <;> omega
  · rintro (cheap|splice|inside|⟨v,shape,found⟩)
    · have even := cheap_even cheap
      have odd : (119842111346575+(2^596*3^6)*z)%2=1 :=
        mod_val ⟨119842111346575,(2^596*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := splice_even splice
      have odd : (119842111346575+(2^596*3^6)*z)%2=1 :=
        mod_val ⟨119842111346575,(2^596*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := interior_even inside
      have odd : (119842111346575+(2^596*3^6)*z)%2=1 :=
        mod_val ⟨119842111346575,(2^596*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    have phase : v = 14980263918321+(2^593*3^6)*z := by omega
    have residue : v%6115295232 = 3905895153 := by
      rw [phase]
      exact mod_val ⟨14980263918321,(2^593*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rcases found with (direct|more)|virtual
    · cases direct <;> omega
    · cases more <;> omega
    · cases virtual <;> omega
  · have mem : (⟨⟨413307928882,220150628352⟩,25,true⟩ : Gate) ∈ Row314FootRank.b243_213 :=
      List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
    have e : (34514528067813682+(2^601*3^8)*z) = value (⟨⟨413307928882,220150628352⟩,25,true⟩ : Gate).form (156775+(2^576*3^0)*z) := by
      change 34514528067813682+(2^601*3^8)*z = 413307928882+220150628352*(156775+(2^576*3^0)*z)
      norm_num; omega
    rw [e]
    exact Row314FootRank.in_foot .of243_213 mem _
  · refine ⟨175549967794+(2^585*3^7)*z, ?_, ?_⟩
    · apply Or.inl
      apply Or.inl
      have phase : (175549967794+(2^585*3^7)*z)%4608=946 :=
        mod_val ⟨175549967794,(2^585*3^7)⟩ z _ _ (by decide) (by decide +kernel)
      refine ⟨phase, _, .breplace243_119, ⟨⟨⟨1977778,1327104⟩,14,false⟩,0,1⟩, ?_, 132279+(2^571*3^3)*z, ?_⟩
      · exact List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
      · change 175549967794+(2^585*3^7)*z = 1977778+1327104*(132279+(2^571*3^3)*z)
        norm_num; omega
    · refine ⟨⟨2102194,1119744⟩, _, .b243_213, ⟨⟨413307928882,220150628352⟩,25,true⟩, ?_, 156775+(2^576*3^0)*z, ?_, ?_⟩
      · exact List.mem_iff_getElem.mpr ⟨9, by decide, rfl⟩
      · change 175549967794+(2^585*3^7)*z = 2102194+1119744*(156775+(2^576*3^0)*z)
        norm_num; omega
      · change 34514528067813682+(2^601*3^8)*z = 413307928882+220150628352*(156775+(2^576*3^0)*z)
        norm_num; omega

/-- book4 idx26: Explicit on the whole progression. -/
theorem explicit_book4_idx26 (z : ℕ) :
    Row314MiddleFootprints.Explicit ((21943496014893874+(2^529*3^8)*z-82)/288) := by
  have hform : (21943496014893874+(2^529*3^8)*z-82)/288 = 76192694496159+(2^524*3^6)*z := by
    have e : 21943496014893874+(2^529*3^8)*z-82 = 288*(76192694496159+(2^524*3^6)*z) := by norm_num; omega
    rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hform]
  have hB : (21943496014893874+(2^529*3^8)*z) = 82+288*(76192694496159+(2^524*3^6)*z) := by norm_num; omega
  apply explicit_of hB
  · exact mod_val ⟨76192694496159,(2^524*3^6)⟩ z _ _ (by decide) (by decide +kernel)
  · have hm : (76192694496159+(2^524*3^6)*z)%32768 = 27551 :=
      mod_val ⟨76192694496159,(2^524*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    omega
  · have hm : (76192694496159+(2^524*3^6)*z)%663552 = 338847 :=
      mod_val ⟨76192694496159,(2^524*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rintro ⟨t, h|h|h|h|h|h⟩ <;> omega
  · rintro (cheap|splice|inside|⟨v,shape,found⟩)
    · have even := cheap_even cheap
      have odd : (76192694496159+(2^524*3^6)*z)%2=1 :=
        mod_val ⟨76192694496159,(2^524*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := splice_even splice
      have odd : (76192694496159+(2^524*3^6)*z)%2=1 :=
        mod_val ⟨76192694496159,(2^524*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := interior_even inside
      have odd : (76192694496159+(2^524*3^6)*z)%2=1 :=
        mod_val ⟨76192694496159,(2^524*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    have phase : v = 9524086812019+(2^521*3^6)*z := by omega
    have residue : v%6115295232 = 2572135795 := by
      rw [phase]
      exact mod_val ⟨9524086812019,(2^521*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rcases found with (direct|more)|virtual
    · cases direct <;> omega
    · cases more <;> omega
    · cases virtual <;> omega
  · have mem : (⟨⟨4783149874,3623878656⟩,27,false⟩ : Gate) ∈ Row314FootRank.b729_233 :=
      List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
    have e : (21943496014893874+(2^529*3^8)*z) = value (⟨⟨4783149874,3623878656⟩,27,false⟩ : Gate).form (6055250+(2^502*3^5)*z) := by
      change 21943496014893874+(2^529*3^8)*z = 4783149874+3623878656*(6055250+(2^502*3^5)*z)
      norm_num; omega
    rw [e]
    exact Row314FootRank.in_foot .of729_233 mem _
  · refine ⟨20340994001842+(2^511*3^13)*z, ?_, ?_⟩
    · apply Or.inr
      have ueq : (20340994001842+(2^511*3^13)*z-946)/4608 = 4414278212+(2^502*3^11)*z := by
        have e : 20340994001842+(2^511*3^13)*z-946 = 4608*(4414278212+(2^502*3^11)*z) := by norm_num; omega
        rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [ueq]
      have residue : (4414278212+(2^502*3^11)*z)%177147 = 129266 :=
        mod_val ⟨4414278212,(2^502*3^11)⟩ z _ _ (by decide) (by decide +kernel)
      have key : ∀ u : ℕ, u%177147 = 129266 → ¬Row314SixWithoutFive.Selected u := by
        intro u hu sel
        cases sel <;> rename_i part <;> cases part <;> omega
      exact key _ residue
    · refine ⟨⟨4433842,3359232⟩, _, .b729_233, ⟨⟨4783149874,3623878656⟩,27,false⟩, ?_, 6055250+(2^502*3^5)*z, ?_, ?_⟩
      · exact List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
      · change 20340994001842+(2^511*3^13)*z = 4433842+3359232*(6055250+(2^502*3^5)*z)
        norm_num; omega
      · change 21943496014893874+(2^529*3^8)*z = 4783149874+3623878656*(6055250+(2^502*3^5)*z)
        norm_num; omega

/-- book5 idx30: Explicit on the whole progression. -/
theorem explicit_book5_idx30 (z : ℕ) :
    Row314MiddleFootprints.Explicit ((130845902819280463666+(2^559*3^8)*z-82)/288) := by
  have hform : (130845902819280463666+(2^559*3^8)*z-82)/288 = 454326051455834943+(2^554*3^6)*z := by
    have e : 130845902819280463666+(2^559*3^8)*z-82 = 288*(454326051455834943+(2^554*3^6)*z) := by norm_num; omega
    rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hform]
  have hB : (130845902819280463666+(2^559*3^8)*z) = 82+288*(454326051455834943+(2^554*3^6)*z) := by norm_num; omega
  apply explicit_of hB
  · exact mod_val ⟨454326051455834943,(2^554*3^6)⟩ z _ _ (by decide) (by decide +kernel)
  · have hm : (454326051455834943+(2^554*3^6)*z)%32768 = 6975 :=
      mod_val ⟨454326051455834943,(2^554*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    omega
  · have hm : (454326051455834943+(2^554*3^6)*z)%663552 = 572223 :=
      mod_val ⟨454326051455834943,(2^554*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rintro ⟨t, h|h|h|h|h|h⟩ <;> omega
  · rintro (cheap|splice|inside|⟨v,shape,found⟩)
    · have even := cheap_even cheap
      have odd : (454326051455834943+(2^554*3^6)*z)%2=1 :=
        mod_val ⟨454326051455834943,(2^554*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := splice_even splice
      have odd : (454326051455834943+(2^554*3^6)*z)%2=1 :=
        mod_val ⟨454326051455834943,(2^554*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := interior_even inside
      have odd : (454326051455834943+(2^554*3^6)*z)%2=1 :=
        mod_val ⟨454326051455834943,(2^554*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    have phase : v = 56790756431979367+(2^551*3^6)*z := by omega
    have residue : v%6115295232 = 3198640999 := by
      rw [phase]
      exact mod_val ⟨56790756431979367,(2^551*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rcases found with (direct|more)|virtual
    · cases direct <;> omega
    · cases more <;> omega
    · cases virtual <;> omega
  · have mem : (⟨⟨7369668863794,7044820107264⟩,30,false⟩ : Gate) ∈ Row314FootRank.b243_11 :=
      List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
    have e : (130845902819280463666+(2^559*3^8)*z) = value (⟨⟨7369668863794,7044820107264⟩,30,false⟩ : Gate).form (18573348+(2^529*3^0)*z) := by
      change 130845902819280463666+(2^559*3^8)*z = 7369668863794+7044820107264*(18573348+(2^529*3^0)*z)
      norm_num; omega
    rw [e]
    exact Row314FootRank.in_foot .of243_11 mem _
  · refine ⟨20797396154290+(2^538*3^7)*z, ?_, ?_⟩
    · apply Or.inr
      have ueq : (20797396154290+(2^538*3^7)*z-946)/4608 = 4513323818+(2^529*3^5)*z := by
        have e : 20797396154290+(2^538*3^7)*z-946 = 4608*(4513323818+(2^529*3^5)*z) := by norm_num; omega
        rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [ueq]
      have residue : (4513323818+(2^529*3^5)*z)%243 = 11 :=
        mod_val ⟨4513323818,(2^529*3^5)⟩ z _ _ (by decide) (by decide +kernel)
      have key : ∀ u : ℕ, u%243 = 11 → ¬Row314SixWithoutFive.Selected u := by
        intro u hu sel
        cases sel <;> rename_i part <;> cases part <;> omega
      exact key _ residue
    · refine ⟨⟨1171378,1119744⟩, _, .b243_11, ⟨⟨7369668863794,7044820107264⟩,30,false⟩, ?_, 18573348+(2^529*3^0)*z, ?_, ?_⟩
      · exact List.mem_iff_getElem.mpr ⟨15, by decide, rfl⟩
      · change 20797396154290+(2^538*3^7)*z = 1171378+1119744*(18573348+(2^529*3^0)*z)
        norm_num; omega
      · change 130845902819280463666+(2^559*3^8)*z = 7369668863794+7044820107264*(18573348+(2^529*3^0)*z)
        norm_num; omega

/-- book6 idx11: Explicit on the whole progression. -/
theorem explicit_book6_idx11 (z : ℕ) :
    Row314MiddleFootprints.Explicit ((110161549671066890290+(2^638*3^8)*z-82)/288) := by
  have hform : (110161549671066890290+(2^638*3^8)*z-82)/288 = 382505380802315591+(2^633*3^6)*z := by
    have e : 110161549671066890290+(2^638*3^8)*z-82 = 288*(382505380802315591+(2^633*3^6)*z) := by norm_num; omega
    rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hform]
  have hB : (110161549671066890290+(2^638*3^8)*z) = 82+288*(382505380802315591+(2^633*3^6)*z) := by norm_num; omega
  apply explicit_of hB
  · exact mod_val ⟨382505380802315591,(2^633*3^6)⟩ z _ _ (by decide) (by decide +kernel)
  · have hm : (382505380802315591+(2^633*3^6)*z)%32768 = 17735 :=
      mod_val ⟨382505380802315591,(2^633*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    omega
  · have hm : (382505380802315591+(2^633*3^6)*z)%663552 = 165191 :=
      mod_val ⟨382505380802315591,(2^633*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rintro ⟨t, h|h|h|h|h|h⟩ <;> omega
  · rintro (cheap|splice|inside|⟨v,shape,found⟩)
    · have even := cheap_even cheap
      have odd : (382505380802315591+(2^633*3^6)*z)%2=1 :=
        mod_val ⟨382505380802315591,(2^633*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := splice_even splice
      have odd : (382505380802315591+(2^633*3^6)*z)%2=1 :=
        mod_val ⟨382505380802315591,(2^633*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := interior_even inside
      have odd : (382505380802315591+(2^633*3^6)*z)%2=1 :=
        mod_val ⟨382505380802315591,(2^633*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    have phase : v = 47813172600289448+(2^630*3^6)*z := by omega
    have residue : v%6115295232 = 2993469608 := by
      rw [phase]
      exact mod_val ⟨47813172600289448,(2^630*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rcases found with (direct|more)|virtual
    · cases direct <;> omega
    · cases more <;> omega
    · cases virtual <;> omega
  · have mem : (⟨⟨4336775218,2415919104⟩,28,true⟩ : Gate) ∈ Row314FootRank.b243_193 :=
      List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
    have e : (110161549671066890290+(2^638*3^8)*z) = value (⟨⟨4336775218,2415919104⟩,28,true⟩ : Gate).form (45598194693+(2^610*3^6)*z) := by
      change 110161549671066890290+(2^638*3^8)*z = 4336775218+2415919104*(45598194693+(2^610*3^6)*z)
      norm_num; omega
    rw [e]
    exact Row314FootRank.in_foot .of243_193 mem _
  · refine ⟨51058304920328626+(2^619*3^13)*z, ?_, ?_⟩
    · apply Or.inr
      have ueq : (51058304920328626+(2^619*3^13)*z-946)/4608 = 11080361310835+(2^610*3^11)*z := by
        have e : 51058304920328626+(2^619*3^13)*z-946 = 4608*(11080361310835+(2^610*3^11)*z) := by norm_num; omega
        rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [ueq]
      have residue : (11080361310835+(2^610*3^11)*z)%177147 = 162274 :=
        mod_val ⟨11080361310835,(2^610*3^11)⟩ z _ _ (by decide) (by decide +kernel)
      have key : ∀ u : ℕ, u%177147 = 162274 → ¬Row314SixWithoutFive.Selected u := by
        intro u hu sel
        cases sel <;> rename_i part <;> cases part <;> omega
      exact key _ residue
    · refine ⟨⟨2010034,1119744⟩, _, .b243_193, ⟨⟨4336775218,2415919104⟩,28,true⟩, ?_, 45598194693+(2^610*3^6)*z, ?_, ?_⟩
      · exact List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
      · change 51058304920328626+(2^619*3^13)*z = 2010034+1119744*(45598194693+(2^610*3^6)*z)
        norm_num; omega
      · change 110161549671066890290+(2^638*3^8)*z = 4336775218+2415919104*(45598194693+(2^610*3^6)*z)
        norm_num; omega

/-- book6 idx14: Explicit on the whole progression. -/
theorem explicit_book6_idx14 (z : ℕ) :
    Row314MiddleFootprints.Explicit ((94029890459040179506+(2^530*3^8)*z-82)/288) := by
  have hform : (94029890459040179506+(2^530*3^8)*z-82)/288 = 326492675205000623+(2^525*3^6)*z := by
    have e : 94029890459040179506+(2^530*3^8)*z-82 = 288*(326492675205000623+(2^525*3^6)*z) := by norm_num; omega
    rw [e]; exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hform]
  have hB : (94029890459040179506+(2^530*3^8)*z) = 82+288*(326492675205000623+(2^525*3^6)*z) := by norm_num; omega
  apply explicit_of hB
  · exact mod_val ⟨326492675205000623,(2^525*3^6)⟩ z _ _ (by decide) (by decide +kernel)
  · have hm : (326492675205000623+(2^525*3^6)*z)%32768 = 28079 :=
      mod_val ⟨326492675205000623,(2^525*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    omega
  · have hm : (326492675205000623+(2^525*3^6)*z)%663552 = 28079 :=
      mod_val ⟨326492675205000623,(2^525*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rintro ⟨t, h|h|h|h|h|h⟩ <;> omega
  · rintro (cheap|splice|inside|⟨v,shape,found⟩)
    · have even := cheap_even cheap
      have odd : (326492675205000623+(2^525*3^6)*z)%2=1 :=
        mod_val ⟨326492675205000623,(2^525*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := splice_even splice
      have odd : (326492675205000623+(2^525*3^6)*z)%2=1 :=
        mod_val ⟨326492675205000623,(2^525*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    · have even := interior_even inside
      have odd : (326492675205000623+(2^525*3^6)*z)%2=1 :=
        mod_val ⟨326492675205000623,(2^525*3^6)⟩ z _ _ (by decide) (by decide +kernel)
      omega
    have phase : v = 40811584400625077+(2^522*3^6)*z := by omega
    have residue : v%6115295232 = 5879074229 := by
      rw [phase]
      exact mod_val ⟨40811584400625077,(2^522*3^6)⟩ z _ _ (by decide) (by decide +kernel)
    rcases found with (direct|more)|virtual
    · cases direct <;> omega
    · cases more <;> omega
    · cases virtual <;> omega
  · have mem : (⟨⟨238504600882,130459631616⟩,29,true⟩ : Gate) ∈ Row314FootRank.b19683_16301 :=
      List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
    have e : (94029890459040179506+(2^530*3^8)*z) = value (⟨⟨238504600882,130459631616⟩,29,true⟩ : Gate).form (720758514+(2^501*3^3)*z) := by
      change 94029890459040179506+(2^530*3^8)*z = 238504600882+130459631616*(720758514+(2^501*3^3)*z)
      norm_num; omega
    rw [e]
    exact Row314FootRank.in_foot .of19683_16301 mem _
  · refine ⟨65372266907348914+(2^510*3^14)*z, ?_, ?_⟩
    · apply Or.inl
      apply Or.inl
      have phase : (65372266907348914+(2^510*3^14)*z)%4608=946 :=
        mod_val ⟨65372266907348914,(2^510*3^14)⟩ z _ _ (by decide) (by decide +kernel)
      refine ⟨phase, _, .breplace729_32, ⟨⟨⟨1261219762,1207959552⟩,27,false⟩,0,1⟩, ?_, 54117926+(2^483*3^12)*z, ?_⟩
      · exact List.mem_iff_getElem.mpr ⟨4, by decide, rfl⟩
      · change 65372266907348914+(2^510*3^14)*z = 1261219762+1207959552*(54117926+(2^483*3^12)*z)
        norm_num; omega
    · refine ⟨⟨165815218,90699264⟩, _, .b19683_16301, ⟨⟨238504600882,130459631616⟩,29,true⟩, ?_, 720758514+(2^501*3^3)*z, ?_, ?_⟩
      · exact List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
      · change 65372266907348914+(2^510*3^14)*z = 165815218+90699264*(720758514+(2^501*3^3)*z)
        norm_num; omega
      · change 94029890459040179506+(2^530*3^8)*z = 238504600882+130459631616*(720758514+(2^501*3^3)*z)
        norm_num; omega
#print axioms explicit_book1_idx15
#print axioms explicit_book1_idx23
#print axioms explicit_book2_idx8
#print axioms explicit_book2_idx12
#print axioms explicit_book3_idx8
#print axioms explicit_book3_idx21
#print axioms explicit_book3_idx24
#print axioms explicit_book3_idx27
#print axioms explicit_book3_idx30
#print axioms explicit_book3_idx32
#print axioms explicit_book4_idx26
#print axioms explicit_book5_idx30
#print axioms explicit_book6_idx11
#print axioms explicit_book6_idx14
end CollatzConjecture.Row314ThreeFloorExplicit14
