import Collatz.Community.Ledger.Row314CriticalOriginal

namespace CollatzConjecture.Row314B15LicensedParent
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314CommonRank (Below)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314CriticalOriginal (old L)

abbrev n (v : ℕ) := 1078+8192*v
abbrev source (a : ℕ) := 6258610+3359232*a
abbrev lower18 (a : ℕ) := 3375837586+1811939328*a
abbrev lower19 (a : ℕ) := 40510050706+21743271936*a
abbrev buyer (a : ℕ) := 182295228178+97844723712*a

/-- The first physical ticket in the registered independent book licenses every cofactor. -/
theorem cheap (v : ℕ) : CheapSix (source (n v)) := by
  left
  refine ⟨by dsimp [source,n]; omega,
    Row314IndependentOwnOne.replace729_70,.breplace729_70,
    ⟨⟨⟨41380786,37748736⟩,22,false⟩,0,1⟩,by exact List.mem_of_getElem? (i:=0) rfl,95+729*v,?_⟩
  change 6258610+3359232*(1078+8192*v)=41380786+37748736*(95+729*v)
  omega

private theorem shield_gate (a : ℕ) (licensed : CheapSix (source a)) (g : Gate)
    (mem : g ∈ Row314FootRank.b729_629)
    (one : value g.form a%576=82) : Shield (value g.form a) := by
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    left
    refine ⟨one,Row314FootRank.b729_629,.of729_629,by decide +kernel,g,mem,?_⟩
    change (g.form.constant+g.form.slope*a)%g.form.slope=_
    simp [Nat.add_mod]
  · right
    exact ⟨source a,licensed,⟨⟨6258610,3359232⟩,Row314FootRank.b729_629,
      Row314CarrySix.Book.b729_629,g,mem,a,rfl,rfl⟩⟩

theorem shield18_of_cheap (a : ℕ) (licensed : CheapSix (source a)) : Shield (lower18 a) :=
  shield_gate a licensed ⟨⟨3375837586,1811939328⟩,26,false⟩ (List.mem_of_getElem? (i:=18) rfl) (by
    change (3375837586+1811939328*a)%576=82; omega)

theorem shield19_of_cheap (a : ℕ) (licensed : CheapSix (source a)) : Shield (lower19 a) :=
  shield_gate a licensed ⟨⟨40510050706,21743271936⟩,28,false⟩ (List.mem_of_getElem? (i:=19) rfl) (by
    change (40510050706+21743271936*a)%576=82; omega)

theorem shield20_of_cheap (a : ℕ) (licensed : CheapSix (source a)) : Shield (buyer a) :=
  shield_gate a licensed ⟨⟨182295228178,97844723712⟩,27,true⟩ (List.mem_of_getElem? (i:=20) rfl) (by
    change (182295228178+97844723712*a)%576=82; omega)

theorem stock_of_terminal_exclusion (v : ℕ)
    (free : ∀ h, ¬Row314CostedPointed.terminal h (buyer (n v))) :
    old (buyer (n v))=L*buyer (n v) := by
  apply Row314CriticalOriginal.at_shield (b:=buyer (n v)) (by dsimp [buyer]; omega) (shield20_of_cheap (n v) (cheap v))
  rintro ⟨_,h,_,_,_,term,_⟩
  exact free h term

theorem grants_of_licensed_stock {P : ℕ → Prop} (a : ℕ) (licensed : CheapSix (source a))
    (stock : old (buyer a)=L*buyer a) (below : Below old P (buyer a)) :
    ThreeLowPairRank.Q P (lower18 a) ∧ ThreeLowPairRank.Q P (lower19 a) := by
  have cap18 := Row314CriticalOriginal.cap_shield (b:=lower18 a) (by dsimp [lower18]; omega) (shield18_of_cheap a licensed)
  have cap19 := Row314CriticalOriginal.cap_shield (b:=lower19 a) (by dsimp [lower19]; omega) (shield19_of_cheap a licensed)
  have h18 : lower18 a<buyer a := by dsimp [lower18,buyer]; omega
  have h19 : lower19 a<buyer a := by dsimp [lower19,buyer]; omega
  exact ⟨below _ (by dsimp [lower18]; omega) (by dsimp [lower18]; omega)
      (by rw [stock]; exact lt_of_le_of_lt cap18 (Nat.mul_lt_mul_of_pos_left h18 Row314CriticalOriginal.lp)),
    below _ (by dsimp [lower19]; omega) (by dsimp [lower19]; omega)
      (by rw [stock]; exact lt_of_le_of_lt cap19 (Nat.mul_lt_mul_of_pos_left h19 Row314CriticalOriginal.lp))⟩

theorem grants_of_stock {P : ℕ → Prop} (v : ℕ)
    (stock : old (buyer (n v))=L*buyer (n v)) (below : Below old P (buyer (n v))) :
    ThreeLowPairRank.Q P (lower18 (n v)) ∧ ThreeLowPairRank.Q P (lower19 (n v)) :=
  grants_of_licensed_stock (n v) (cheap v) stock below

#print axioms cheap
#print axioms shield20_of_cheap
#print axioms grants_of_stock
end CollatzConjecture.Row314B15LicensedParent
