import Collatz.Community.Ledger.TriplingLowerFirstDepthZeroFrontier

namespace CollatzConjecture.TriplingLowerFirstPositiveReturn
open Function

private theorem label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (m x : ℕ) : P x ↔ P (shortcutStep^[m] x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply]; exact (hp x).trans (ih _)

private theorem at_cycle {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {s : ℕ} (hs : s=1 ∨ s=2) (u : ℕ) : P (s+4*u) ↔ P (s+3*u) := by
  have e : shortcutStep^[2] (s+4*u) = s+3*u := by
    rw [show s+4*u=s+2^2*u by ring, shortcutIterate_add_pow]
    rcases hs with rfl|rfl
    · rw [show shortcutStep^[2] 1=1 by decide,show shortcutSlope 2 1=3 by decide]
    · rw [show shortcutStep^[2] 2=2 by decide,show shortcutSlope 2 2=3 by decide]
  exact e ▸ label hp 2 _

private theorem transport {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {x m d : ℕ} (hm : shortcutStep^[m] x=1 ∨ shortcutStep^[m] x=2)
    (hd : 2^m ∣ d) : P (x+4*d) ↔ P (x+3*d) := by
  obtain ⟨s,rfl⟩:=hd
  have h₁ := label hp m (x+4*(2^m*s))
  have h₂ := label hp m (x+3*(2^m*s))
  rw [show x+4*(2^m*s)=x+2^m*(4*s) by ring,shortcutIterate_add_pow] at h₁
  rw [show x+3*(2^m*s)=x+2^m*(3*s) by ring,shortcutIterate_add_pow] at h₂
  have hc := at_cycle hp hm (shortcutSlope m x*s)
  ring_nf at h₁ h₂ hc ⊢
  exact h₁.trans (hc.trans h₂.symm)

private theorem center_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {x m : ℕ} (hm : shortcutStep^[m] x=1 ∨ shortcutStep^[m] x=2) : P x ↔ P 1 := by
  rcases hm with h|h
  · simpa only [h] using label hp m x
  · have h₂ : P 2 ↔ P 1 := by simpa only [show shortcutStep 2=1 by decide] using hp 2
    exact (h ▸ label hp m x).trans h₂

private theorem light {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (z : ℕ) : W (19+864*z) ≤ 19+864*z := by
  apply hw.2.2
  · unfold extendedTriplingWeight; split_ifs <;> omega
  · exact Or.inl (by omega)
  · omega

/-- Two verified visits of the center labels to the positive cycle give the
original comparison on every indicated lift. The strict comparison is at
index a+3d, below the original a+4d. -/
theorem of_center_visits {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    (a m n d : ℕ) (ha : 3 ∣ a)
    (hm : shortcutStep^[m] (17+243*a)=1 ∨ shortcutStep^[m] (17+243*a)=2)
    (hn : shortcutStep^[n] (16+243*a)=1 ∨ shortcutStep^[n] (16+243*a)=2)
    (hdm : 2^m ∣ d) (hdn : 2^n ∣ d)
    (below : TriplingAgreementBelowWith W P (19+288*(a+4*d))) :
    P (17+243*(a+4*d)) ↔ P (16+243*(a+4*d)) := by
  by_cases hz : d=0
  · subst d
    simpa using (center_label hp hm).trans (center_label hp hn).symm
  obtain ⟨r,hr⟩:=ha
  let b := 19+288*(a+3*d)
  have cost : W b < W (19+288*(a+4*d)) := by
    have hc : b=19+864*(r+d) := by dsimp [b]; omega
    calc
      W b ≤ b := hc ▸ light hw (r+d)
      _ < 19+288*(a+4*d) := by dsimp [b]; omega
      _ ≤ _ := (extendedTriplingWeight_ge _).trans (hw.1 _)
  have g := below b (by dsimp [b];omega) (by dsimp [b];omega) cost
  obtain ⟨h₁,h₂,_,_⟩ := TriplingLowerFirstDepthZeroFrontier.row_orbits (a+3*d)
  have hpa := label hp 5 b
  have hpb := label hp 5 (9*b-1)
  change shortcutStep^[5] b = _ at h₁
  change shortcutStep^[5] (9*b-1) = _ at h₂
  rw [h₁] at hpa
  rw [h₂] at hpb
  have t₁ := transport hp hm (dvd_mul_of_dvd_right hdm 243)
  have t₂ := transport hp hn (dvd_mul_of_dvd_right hdn 243)
  have cmp := hpa.symm.trans (g.trans hpb)
  ring_nf at cmp t₁ t₂ ⊢
  exact t₁.trans (cmp.trans t₂.symm)

/-- The lower-first row closes at its original rank on all multiples of 1024. -/
theorem of_dvd_1024 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {k : ℕ} (hk : 1024 ∣ k) (below : TriplingAgreementBelowWith W P (19+288*k)) :
    P (17+243*k) ↔ P (16+243*k) := by
  obtain ⟨s,rfl⟩:=hk
  have shift : 0 + 4*(256*s)=1024*s := by ring
  have h := of_center_visits hp hw 0 8 3 (256*s) (by decide)
    (Or.inr (by decide)) (Or.inr (by decide)) (by exact dvd_mul_right _ _)
    (by exact ⟨32*s,by ring⟩) (shift.symm ▸ below)
  simpa only [shift] using h

private abbrev repairGate (r : ℕ) := 21332041732+26121388032*r
private abbrev repairDonor (r : ℕ) := 2999818369+3673320192*r

private theorem avoid {x m n a : ℕ} (hd : n ∣ m) (hr : x % n ≠ a % n) :
    x%m ≠ a := by
  intro h
  apply hr
  rw [← Nat.mod_mod_of_dvd x hd,h]

private theorem ordinary_weight {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {x : ℕ} (hx : x%16=3 ∨ x%16=4)
    (h1 : x%4782969≠1) (h17 : x%4782969≠4782952) : W x ≤ x := by
  have bin (m a : ℕ) (hm : 16∣m) (ha : a%16≠3) (ha' : a%16≠4) : x%m≠a :=
    avoid hm (by rcases hx with h|h <;> omega)
  apply hw.2.2
  · simp only [extendedTriplingWeight,bin 8192 2031 (by decide) (by decide) (by decide),
      bin 16 1 (by decide) (by decide) (by decide),h1,h17,
      bin 1099511627776 1099511627759 (by decide) (by decide) (by decide),
      bin 1099511627776 1099511627768 (by decide) (by decide) (by decide),
      bin 1099511627776 1099511627775 (by decide) (by decide) (by decide),
      bin 1099511627776 0 (by decide) (by decide) (by decide), ite_false, one_mul]
  · exact Or.inl (by rcases hx with h|h <;> omega)
  · exact bin _ _ (by decide) (by decide) (by decide)

private theorem trit_parameter {t : ℕ} (ht : Odd t)
    (h : (19+73728*t)%4782969=4782952) : ∃ r, t=868003+1062882*r := by
  obtain ⟨s,hs⟩:=ht
  obtain ⟨q,hq⟩ : ∃ q, 4782952+4782969*q=19+73728*t := by
    exact ⟨_,h ▸ Nat.mod_add_div (19+73728*t) 4782969⟩
  clear h
  have eq : 16384*(s:ℤ) = 523245+531441*(q:ℤ) := by
    have u : (4782952:ℤ)+4782969*(q:ℤ)=19+73728*(t:ℤ) := by exact_mod_cast hq
    have v : (t:ℤ)=2*(s:ℤ)+1 := by exact_mod_cast hs
    linarith only [u,v]
  let z : ℤ := -2799*((s:ℤ)-434001)+90790*((q:ℤ)-13379)
  have zz : (s:ℤ)=434001+531441*z := by dsimp [z];linarith only [eq]
  clear hq eq
  have hz : 0≤z := by omega
  exact ⟨z.toNat,by omega⟩

private theorem repair {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {t : ℕ} (ht : Odd t) (h : (19+73728*t)%4782969=4782952)
    (below : TriplingAgreementBelowWith W P (19+147456*t)) :
    P (2+6561*t) ↔ P 1 := by
  obtain ⟨r,hr⟩ := trit_parameter ht h
  subst t
  let g := repairGate r
  let n := repairDonor r
  have right : shortcutStep^[13] (9*g-1)=2+6561*(868003+1062882*r) := by
    rw [show 9*g-1=191988375587+2^13*(28697814*r) by dsimp [g,repairGate];omega,
      shortcutIterate_add_pow,show shortcutStep^[13] 191988375587=5694967685 by decide,
      show shortcutSlope 13 191988375587=243 by decide]
    omega
  have left : shortcutStep^[6] g=n := by
    rw [show g=21332041732+2^6*(408146688*r) by dsimp [g,repairGate];omega,
      shortcutIterate_add_pow,show shortcutStep^[6] 21332041732=2999818369 by decide,
      show shortcutSlope 6 21332041732=9 by decide]
    dsimp [n,repairDonor];omega
  have wg : W g ≤ g := by
    have h₂ : g%16=4 := by dsimp [g,repairGate];omega
    have h₃ : g%27=19 := by dsimp [g,repairGate];omega
    exact ordinary_weight hw (Or.inr h₂)
      (avoid (by decide : 27∣4782969) (by rw [h₃];decide))
      (avoid (by decide : 27∣4782969) (by rw [h₃];decide))
  have rank := (extendedTriplingWeight_ge (19+147456*(868003+1062882*r))).trans
    (hw.1 _)
  have use := below g (by dsimp [g,repairGate];omega) (by dsimp [g,repairGate];omega)
    (wg.trans_lt ((by dsimp [g,repairGate];omega : g<19+147456*(868003+1062882*r)).trans_le rank))
  have paid := TriplingInitialInterval38.initial_interval hp hw below
    (show 0<n by dsimp [n,repairDonor];omega)
    (show 38*n<W _ by dsimp [n,repairDonor];omega)
  exact (right ▸ label hp 13 (9*g-1)).symm.trans
    (use.symm.trans ((left ▸ label hp 6 g).trans paid))

/-- One fewer dyadic digit uses the short 19/170 comparison. Its ternary
minus-seventeen charge is repaired by a single smaller comparison. -/
theorem of_dvd_512 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {k : ℕ} (hk : 512 ∣ k) (below : TriplingAgreementBelowWith W P (19+288*k)) :
    P (17+243*k) ↔ P (16+243*k) := by
  obtain ⟨t,rfl⟩ := hk
  rcases Nat.even_or_odd t with he|ht
  · obtain ⟨s,hs⟩:=he
    apply of_dvd_1024 hp hw (k:=512*t) _ below
    exact ⟨s,by omega⟩
  have hb : 19+288*(512*t)=19+147456*t := by ring
  rw [hb] at below
  have rank := (extendedTriplingWeight_ge (19+147456*t)).trans (hw.1 _)
  have hl : shortcutStep^[9] (17+243*(512*t))=1+6561*t := by
    rw [show 17+243*(512*t)=17+2^9*(243*t) by ring, shortcutIterate_add_pow,
      show shortcutStep^[9] 17=1 by decide, show shortcutSlope 9 17=27 by decide];ring
  have hr : shortcutStep^[9] (16+243*(512*t))=2+6561*t := by
    rw [show 16+243*(512*t)=16+2^9*(243*t) by ring, shortcutIterate_add_pow,
      show shortcutStep^[9] 16=2 by decide, show shortcutSlope 9 16=27 by decide];ring
  have p₁ : P (1+6561*t) ↔ P 1 := by
    obtain ⟨s,hs⟩:=ht
    have eq : 1+6561*t=2*(3281+6561*s) := by omega
    have step : shortcutStep (1+6561*t)=3281+6561*s := by
      rw [eq]; simpa only [iterate_one,pow_one] using shortcutFork_halvings 1 (3281+6561*s)
    exact (step ▸ hp (1+6561*t)).trans (TriplingInitialInterval38.initial_interval
      hp hw below (show 0<3281+6561*s by omega) (show 38*(3281+6561*s)<W _ by omega))
  have p₂ : P (2+6561*t) ↔ P 1 := by
    by_cases bad : (19+73728*t)%4782969=4782952
    · exact repair hp hw ht bad below
    let c := 19+73728*t
    have fee : W c < W (19+147456*t) := by
      by_cases one : c%4782969=1
      · have big : 1048576*(19+147456*t) ≤ W (19+147456*t) := by
          apply le_trans _ (hw.1 _)
          have q := Nat.mod_add_div c 4782969
          rw [one] at q
          have eq : 19+147456*t=4782952+4782969*(2*(c/4782969)-1) := by
            dsimp [c] at q ⊢; omega
          have pm : (19+147456*t)%4782969=4782952 := by rw [eq,Nat.add_mul_mod_self_left]
          simp [extendedTriplingWeight,pm]
        exact (hw.2.1 c).trans_lt ((by dsimp [c];have := ht.pos;omega :
          1048576*c < 1048576*(19+147456*t)).trans_le big)
      · have wc : W c ≤ c := by
          exact ordinary_weight hw (Or.inl (by dsimp [c];omega)) one bad
        exact wc.trans_lt ((by dsimp [c];have := ht.pos;omega : c<19+147456*t).trans_le rank)
    have bridge := triplingPositive_nineteenShortBridge (W:=W) hp (m:=2) (v:=t)
      (by decide) ht (by rw [show 19+2^13*(3^2*t)=c by dsimp [c];ring];exact fee) below
    have pure := TriplingInitialInterval38.initial_interval hp hw below
      (show 0<729*t by have := ht.pos;omega) (show 38*(729*t)<W _ by omega)
    change P (729*t) ↔ P (2+6561*t) at bridge
    exact bridge.symm.trans pure
  exact (hl ▸ label hp 9 _).trans (p₁.trans (p₂.symm.trans (hr ▸ label hp 9 _).symm))

#print axioms of_dvd_512
#print axioms of_center_visits
#print axioms of_dvd_1024
end CollatzConjecture.TriplingLowerFirstPositiveReturn
