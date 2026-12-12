import Collatz.Community.Ledger.Row314MiddleCrossed1532Cut

/-! The nine Middle-Kept classes of crossed cells 15 and 32 allowed by `Row314CrossedH2All`
are Kept for every parameter: each caller is a companion-book gate value (so `Foot`, hence
protected) and the image of a `CheapSix` source under a `CarrySix` edge, so it is a
`SixDonor` and cannot be promoted. Same argument as `MiddleCrossed27.direct`. -/

namespace CollatzConjecture.Row314Crossed1532Kept
open Original54Crossed (B)
open Row314MiddleFootprints (Kept)
open Row314TwoFamilyIndependentFootprints (CheapSix protected_five_iff)
open Row314FootRank (Foot CompanionBook)
open ThreeHeightSixGateCertificates (Form Gate value)

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

section k32A
private theorem gate_mem32A : (Row314FootRank.b2187_2058[5]'(by decide)) ∈ Row314FootRank.b2187_2058 := List.getElem_mem _
private theorem gate_form32A : (Row314FootRank.b2187_2058[5]'(by decide)).form = ⟨2310221974834,1190155742208⟩ := by decide +kernel
private theorem ticket_mem32A : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 := List.getElem_mem _
private theorem ticket_form32A : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by decide +kernel

def src32A (k : ℕ) : ℕ := 65382667578262450 + 173133498956120064*k

/-- Cell 32, class `q = 48768888 + 129140163 k`. -/
theorem kept_32A (k : ℕ) : Kept (B 32 (48768888 + 129140163*k)) := by
  have target : B 32 (48768888 + 129140163*k) = value (Row314FootRank.b2187_2058[5]'(by decide)).form (6487858689 + 17179869184*k) := by
    rw [gate_form32A]; show 117780056455474 + 158329674399744*(48768888 + 129140163*k) = _; unfold value; ring
  have ft : Foot (B 32 (48768888 + 129140163*k)) := by
    refine ⟨_, CompanionBook.of2187_2058, _, gate_mem32A, ?_⟩
    rw [target, gate_form32A]; unfold value; exact Nat.add_mul_mod_self_left _ _ _
  have hsrc : value ⟨19561906,10077696⟩ (6487858689 + 17179869184*k) = src32A k := by unfold value src32A; ring
  have cheap : CheapSix (src32A k) := by
    unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by unfold src32A; omega, _, .breplace729_547, _, ticket_mem32A, 36950382700 + 97844723712*k, ?_⟩
    rw [ticket_form32A]; unfold src32A value; ring
  have edge : Row314CarrySix.Edge (src32A k) (B 32 (48768888 + 129140163*k)) := by
    rw [← hsrc]; exact ⟨⟨19561906,10077696⟩, _, .b2187_2058, _, gate_mem32A, _, rfl, target⟩
  exact ⟨(protected_five_iff _).mpr (.inr (.inl ft)),
    fun h => h.2.2.2.2 (.inl ⟨_, .inl cheap, edge⟩)⟩
end k32A

section k32B
private theorem gate_mem32B : (Row314FootRank.b59049_6090[14]'(by decide)) ∈ Row314FootRank.b59049_6090 := List.getElem_mem _
private theorem gate_form32B : (Row314FootRank.b59049_6090[14]'(by decide)).form = ⟨67582672906546,32134205039616⟩ := by decide +kernel
private theorem ticket_mem32B : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 := List.getElem_mem _
private theorem ticket_form32B : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by decide +kernel

def src32B (k : ℕ) : ℕ := 2284768878476673970 + 4674604471815241728*k

/-- Cell 32, class `q = 1704207603 + 3486784401 k`. -/
theorem kept_32B (k : ℕ) : Kept (B 32 (1704207603 + 3486784401*k)) := by
  have target : B 32 (1704207603 + 3486784401*k) = value (Row314FootRank.b59049_6090[14]'(by decide)).form (8396866660 + 17179869184*k) := by
    rw [gate_form32B]; show 117780056455474 + 158329674399744*(1704207603 + 3486784401*k) = _; unfold value; ring
  have ft : Foot (B 32 (1704207603 + 3486784401*k)) := by
    refine ⟨_, CompanionBook.of59049_6090, _, gate_mem32B, ?_⟩
    rw [target, gate_form32B]; unfold value; exact Nat.add_mul_mod_self_left _ _ _
  have hsrc : value ⟨572259250,272097792⟩ (8396866660 + 17179869184*k) = src32B k := by unfold value src32B; ring
  have cheap : CheapSix (src32B k) := by
    unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by unfold src32B; omega, _, .breplace729_547, _, ticket_mem32B, 1291215050860 + 2641807540224*k, ?_⟩
    rw [ticket_form32B]; unfold src32B value; ring
  have edge : Row314CarrySix.Edge (src32B k) (B 32 (1704207603 + 3486784401*k)) := by
    rw [← hsrc]; exact ⟨⟨572259250,272097792⟩, _, .b59049_6090, _, gate_mem32B, _, rfl, target⟩
  exact ⟨(protected_five_iff _).mpr (.inr (.inl ft)),
    fun h => h.2.2.2.2 (.inl ⟨_, .inl cheap, edge⟩)⟩
end k32B

section k32C
private theorem gate_mem32C : (Row314FootRank.b59049_52017[14]'(by decide)) ∈ Row314FootRank.b59049_52017 := List.getElem_mem _
private theorem gate_form32C : (Row314FootRank.b59049_52017[14]'(by decide)).form = ⟨92575943492914,32134205039616⟩ := by decide +kernel
private theorem ticket_mem32C : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 := List.getElem_mem _
private theorem ticket_form32C : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by decide +kernel

def src32C (k : ℕ) : ℕ := 2804169375345034162 + 4674604471815241728*k

/-- Cell 32, class `q = 2091628092 + 3486784401 k`. -/
theorem kept_32C (k : ℕ) : Kept (B 32 (2091628092 + 3486784401*k)) := by
  have target : B 32 (2091628092 + 3486784401*k) = value (Row314FootRank.b59049_52017[14]'(by decide)).form (10305741013 + 17179869184*k) := by
    rw [gate_form32C]; show 117780056455474 + 158329674399744*(2091628092 + 3486784401*k) = _; unfold value; ring
  have ft : Foot (B 32 (2091628092 + 3486784401*k)) := by
    refine ⟨_, CompanionBook.of59049_52017, _, gate_mem32C, ?_⟩
    rw [target, gate_form32C]; unfold value; exact Nat.add_mul_mod_self_left _ _ _
  have hsrc : value ⟨783890866,272097792⟩ (10305741013 + 17179869184*k) = src32C k := by unfold value src32C; ring
  have cheap : CheapSix (src32C k) := by
    unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by unfold src32C; omega, _, .breplace729_547, _, ticket_mem32C, 1584749221996 + 2641807540224*k, ?_⟩
    rw [ticket_form32C]; unfold src32C value; ring
  have edge : Row314CarrySix.Edge (src32C k) (B 32 (2091628092 + 3486784401*k)) := by
    rw [← hsrc]; exact ⟨⟨783890866,272097792⟩, _, .b59049_52017, _, gate_mem32C, _, rfl, target⟩
  exact ⟨(protected_five_iff _).mpr (.inr (.inl ft)),
    fun h => h.2.2.2.2 (.inl ⟨_, .inl cheap, edge⟩)⟩
end k32C

section k32D
private theorem gate_mem32D : (Row314FootRank.b59049_25773[14]'(by decide)) ∈ Row314FootRank.b59049_25773 := List.getElem_mem _
private theorem gate_form32D : (Row314FootRank.b59049_25773[14]'(by decide)).form = ⟨78294074586418,32134205039616⟩ := by decide +kernel
private theorem ticket_mem32D : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈ Row314IndependentOwnOne.replace729_547 := List.getElem_mem _
private theorem ticket_form32D : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form = ⟨1328050,1769472⟩ := by decide +kernel

def src32D (k : ℕ) : ℕ := 3842970369081754546 + 4674604471815241728*k

/-- Cell 32, class `q = 2866469070 + 3486784401 k`. -/
theorem kept_32D (k : ℕ) : Kept (B 32 (2866469070 + 3486784401*k)) := by
  have target : B 32 (2866469070 + 3486784401*k) = value (Row314FootRank.b59049_25773[14]'(by decide)).form (14123489721 + 17179869184*k) := by
    rw [gate_form32D]; show 117780056455474 + 158329674399744*(2866469070 + 3486784401*k) = _; unfold value; ring
  have ft : Foot (B 32 (2866469070 + 3486784401*k)) := by
    refine ⟨_, CompanionBook.of59049_25773, _, gate_mem32D, ?_⟩
    rw [target, gate_form32D]; unfold value; exact Nat.add_mul_mod_self_left _ _ _
  have hsrc : value ⟨662958514,272097792⟩ (14123489721 + 17179869184*k) = src32D k := by unfold value src32D; ring
  have cheap : CheapSix (src32D k) := by
    unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by unfold src32D; omega, _, .breplace729_547, _, ticket_mem32D, 2171817564268 + 2641807540224*k, ?_⟩
    rw [ticket_form32D]; unfold src32D value; ring
  have edge : Row314CarrySix.Edge (src32D k) (B 32 (2866469070 + 3486784401*k)) := by
    rw [← hsrc]; exact ⟨⟨662958514,272097792⟩, _, .b59049_25773, _, gate_mem32D, _, rfl, target⟩
  exact ⟨(protected_five_iff _).mpr (.inr (.inl ft)),
    fun h => h.2.2.2.2 (.inl ⟨_, .inl cheap, edge⟩)⟩
end k32D

section k15A
private theorem gate_mem15A : (Row314FootRank.b2187_2058[5]'(by decide)) ∈ Row314FootRank.b2187_2058 := List.getElem_mem _
private theorem gate_form15A : (Row314FootRank.b2187_2058[5]'(by decide)).form = ⟨2310221974834,1190155742208⟩ := by decide +kernel
private theorem ticket_mem15A : (Row314IndependentOwnOne.replace729_338[11]'(by decide)) ∈ Row314IndependentOwnOne.replace729_338 := List.getElem_mem _
private theorem ticket_form15A : (Row314IndependentOwnOne.replace729_338[11]'(by decide)).gate.form = ⟨11904897970,4831838208⟩ := by decide +kernel

def src15A (k : ℕ) : ℕ := 4317072741298 + 10567230160896*k

/-- Cell 15, class `q = 13506085517 + 33059881728 k`. -/
theorem kept_15A (k : ℕ) : Kept (B 15 (13506085517 + 33059881728*k)) := by
  have target : B 15 (13506085517 + 33059881728*k) = value (Row314FootRank.b2187_2058[5]'(by decide)).form (428377 + 1048576*k) := by
    rw [gate_form15A]; show 27154738 + 37748736*(13506085517 + 33059881728*k) = _; unfold value; ring
  have ft : Foot (B 15 (13506085517 + 33059881728*k)) := by
    refine ⟨_, CompanionBook.of2187_2058, _, gate_mem15A, ?_⟩
    rw [target, gate_form15A]; unfold value; exact Nat.add_mul_mod_self_left _ _ _
  have hsrc : value ⟨19561906,10077696⟩ (428377 + 1048576*k) = src15A k := by unfold value src15A; ring
  have cheap : CheapSix (src15A k) := by
    unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by unfold src15A; omega, _, .breplace729_338, _, ticket_mem15A, 891 + 2187*k, ?_⟩
    rw [ticket_form15A]; unfold src15A value; ring
  have edge : Row314CarrySix.Edge (src15A k) (B 15 (13506085517 + 33059881728*k)) := by
    rw [← hsrc]; exact ⟨⟨19561906,10077696⟩, _, .b2187_2058, _, gate_mem15A, _, rfl, target⟩
  exact ⟨(protected_five_iff _).mpr (.inr (.inl ft)),
    fun h => h.2.2.2.2 (.inl ⟨_, .inl cheap, edge⟩)⟩
end k15A

section k15B
private theorem gate_mem15B : (Row314FootRank.b59049_25773[14]'(by decide)) ∈ Row314FootRank.b59049_25773 := List.getElem_mem _
private theorem gate_form15B : (Row314FootRank.b59049_25773[14]'(by decide)).form = ⟨78294074586418,32134205039616⟩ := by decide +kernel
private theorem ticket_mem15B : (Row314IndependentOwnOne.replace729_338[11]'(by decide)) ∈ Row314IndependentOwnOne.replace729_338 := List.getElem_mem _
private theorem ticket_form15B : (Row314IndependentOwnOne.replace729_338[11]'(by decide)).gate.form = ⟨11904897970,4831838208⟩ := by decide +kernel

def src15B (k : ℕ) : ℕ := 71416809935794 + 285315214344192*k

/-- Cell 15, class `q = 223429532045 + 892616806656 k`. -/
theorem kept_15B (k : ℕ) : Kept (B 15 (223429532045 + 892616806656*k)) := by
  have target : B 15 (223429532045 + 892616806656*k) = value (Row314FootRank.b59049_25773[14]'(by decide)).form (262465 + 1048576*k) := by
    rw [gate_form15B]; show 27154738 + 37748736*(223429532045 + 892616806656*k) = _; unfold value; ring
  have ft : Foot (B 15 (223429532045 + 892616806656*k)) := by
    refine ⟨_, CompanionBook.of59049_25773, _, gate_mem15B, ?_⟩
    rw [target, gate_form15B]; unfold value; exact Nat.add_mul_mod_self_left _ _ _
  have hsrc : value ⟨662958514,272097792⟩ (262465 + 1048576*k) = src15B k := by unfold value src15B; ring
  have cheap : CheapSix (src15B k) := by
    unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by unfold src15B; omega, _, .breplace729_338, _, ticket_mem15B, 14778 + 59049*k, ?_⟩
    rw [ticket_form15B]; unfold src15B value; ring
  have edge : Row314CarrySix.Edge (src15B k) (B 15 (223429532045 + 892616806656*k)) := by
    rw [← hsrc]; exact ⟨⟨662958514,272097792⟩, _, .b59049_25773, _, gate_mem15B, _, rfl, target⟩
  exact ⟨(protected_five_iff _).mpr (.inr (.inl ft)),
    fun h => h.2.2.2.2 (.inl ⟨_, .inl cheap, edge⟩)⟩
end k15B

section k15C
private theorem gate_mem15C : (Row314FootRank.b59049_52017[14]'(by decide)) ∈ Row314FootRank.b59049_52017 := List.getElem_mem _
private theorem gate_form15C : (Row314FootRank.b59049_52017[14]'(by decide)).form = ⟨92575943492914,32134205039616⟩ := by decide +kernel
private theorem ticket_mem15C : (Row314IndependentOwnOne.replace729_338[11]'(by decide)) ∈ Row314IndependentOwnOne.replace729_338 := List.getElem_mem _
private theorem ticket_form15C : (Row314IndependentOwnOne.replace729_338[11]'(by decide)).gate.form = ⟨11904897970,4831838208⟩ := by decide +kernel

def src15C (k : ℕ) : ℕ := 103118500418482 + 285315214344192*k

/-- Cell 15, class `q = 322609177229 + 892616806656 k`. -/
theorem kept_15C (k : ℕ) : Kept (B 15 (322609177229 + 892616806656*k)) := by
  have target : B 15 (322609177229 + 892616806656*k) = value (Row314FootRank.b59049_52017[14]'(by decide)).form (378973 + 1048576*k) := by
    rw [gate_form15C]; show 27154738 + 37748736*(322609177229 + 892616806656*k) = _; unfold value; ring
  have ft : Foot (B 15 (322609177229 + 892616806656*k)) := by
    refine ⟨_, CompanionBook.of59049_52017, _, gate_mem15C, ?_⟩
    rw [target, gate_form15C]; unfold value; exact Nat.add_mul_mod_self_left _ _ _
  have hsrc : value ⟨783890866,272097792⟩ (378973 + 1048576*k) = src15C k := by unfold value src15C; ring
  have cheap : CheapSix (src15C k) := by
    unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by unfold src15C; omega, _, .breplace729_338, _, ticket_mem15C, 21339 + 59049*k, ?_⟩
    rw [ticket_form15C]; unfold src15C value; ring
  have edge : Row314CarrySix.Edge (src15C k) (B 15 (322609177229 + 892616806656*k)) := by
    rw [← hsrc]; exact ⟨⟨783890866,272097792⟩, _, .b59049_52017, _, gate_mem15C, _, rfl, target⟩
  exact ⟨(protected_five_iff _).mpr (.inr (.inl ft)),
    fun h => h.2.2.2.2 (.inl ⟨_, .inl cheap, edge⟩)⟩
end k15C

section k15D
private theorem gate_mem15D : (Row314FootRank.b59049_6090[14]'(by decide)) ∈ Row314FootRank.b59049_6090 := List.getElem_mem _
private theorem gate_form15D : (Row314FootRank.b59049_6090[14]'(by decide)).form = ⟨67582672906546,32134205039616⟩ := by decide +kernel
private theorem ticket_mem15D : (Row314IndependentOwnOne.replace729_338[11]'(by decide)) ∈ Row314IndependentOwnOne.replace729_338 := List.getElem_mem _
private theorem ticket_form15D : (Row314IndependentOwnOne.replace729_338[11]'(by decide)).gate.form = ⟨11904897970,4831838208⟩ := by decide +kernel

def src15D (k : ℕ) : ℕ := 261626952831922 + 285315214344192*k

/-- Cell 15, class `q = 818507403149 + 892616806656 k`. -/
theorem kept_15D (k : ℕ) : Kept (B 15 (818507403149 + 892616806656*k)) := by
  have target : B 15 (818507403149 + 892616806656*k) = value (Row314FootRank.b59049_6090[14]'(by decide)).form (961516 + 1048576*k) := by
    rw [gate_form15D]; show 27154738 + 37748736*(818507403149 + 892616806656*k) = _; unfold value; ring
  have ft : Foot (B 15 (818507403149 + 892616806656*k)) := by
    refine ⟨_, CompanionBook.of59049_6090, _, gate_mem15D, ?_⟩
    rw [target, gate_form15D]; unfold value; exact Nat.add_mul_mod_self_left _ _ _
  have hsrc : value ⟨572259250,272097792⟩ (961516 + 1048576*k) = src15D k := by unfold value src15D; ring
  have cheap : CheapSix (src15D k) := by
    unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by unfold src15D; omega, _, .breplace729_338, _, ticket_mem15D, 54144 + 59049*k, ?_⟩
    rw [ticket_form15D]; unfold src15D value; ring
  have edge : Row314CarrySix.Edge (src15D k) (B 15 (818507403149 + 892616806656*k)) := by
    rw [← hsrc]; exact ⟨⟨572259250,272097792⟩, _, .b59049_6090, _, gate_mem15D, _, rfl, target⟩
  exact ⟨(protected_five_iff _).mpr (.inr (.inl ft)),
    fun h => h.2.2.2.2 (.inl ⟨_, .inl cheap, edge⟩)⟩
end k15D

section k15E
private theorem gate_mem15E : (Row314FootRank.b729_577[3]'(by decide)) ∈ Row314FootRank.b729_577 := List.getElem_mem _
private theorem gate_form15E : (Row314FootRank.b729_577[3]'(by decide)).form = ⟨3900307762,2176782336⟩ := by decide +kernel
private theorem ticket_mem15E : (Row314IndependentOwnOne.replace2187_782[8]'(by decide)) ∈ Row314IndependentOwnOne.replace2187_782 := List.getElem_mem _
private theorem ticket_form15E : (Row314IndependentOwnOne.replace2187_782[8]'(by decide)).gate.form = ⟨27648369586,77309411328⟩ := by decide +kernel

def src15E (k : ℕ) : ℕ := 40769708139442 + 56358560858112*k

/-- Cell 15, class `q = 699858423 + 967458816 k`. -/
theorem kept_15E (k : ℕ) : Kept (B 15 (699858423 + 967458816*k)) := by
  have target : B 15 (699858423 + 967458816*k) = value (Row314FootRank.b729_577[3]'(by decide)).form (12136614 + 16777216*k) := by
    rw [gate_form15E]; show 27154738 + 37748736*(699858423 + 967458816*k) = _; unfold value; ring
  have ft : Foot (B 15 (699858423 + 967458816*k)) := by
    refine ⟨_, CompanionBook.of729_577, _, gate_mem15E, ?_⟩
    rw [target, gate_form15E]; unfold value; exact Nat.add_mul_mod_self_left _ _ _
  have hsrc : value ⟨6018994,3359232⟩ (12136614 + 16777216*k) = src15E k := by unfold value src15E; ring
  have cheap : CheapSix (src15E k) := by
    unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by unfold src15E; omega, _, .breplace2187_782, _, ticket_mem15E, 527 + 729*k, ?_⟩
    rw [ticket_form15E]; unfold src15E value; ring
  have edge : Row314CarrySix.Edge (src15E k) (B 15 (699858423 + 967458816*k)) := by
    rw [← hsrc]; exact ⟨⟨6018994,3359232⟩, _, .b729_577, _, gate_mem15E, _, rfl, target⟩
  exact ⟨(protected_five_iff _).mpr (.inr (.inl ft)),
    fun h => h.2.2.2.2 (.inl ⟨_, .inl cheap, edge⟩)⟩
end k15E

end CollatzConjecture.Row314Crossed1532Kept
