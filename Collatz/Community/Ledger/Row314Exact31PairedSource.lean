import Collatz.Community.Ledger.Row314Exact31ChargeBuyer

namespace CollatzConjecture.Row314Exact31PairedSource
open Row314Exact31ChargeBuyer (source)
open Row314Exact31ThirdCharge (buyer)
open Row314RunOneSourceOriginal (stock)
open Row314RunOneSourceOriginalClient (Witness selected_stock)
open Row314AffineWordReplay (sound)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev parameter (j : ℕ) := 4045489162954+4398046511104*j
abbrev donor (j : ℕ) := 62540313544519432094435122+67990593154112416930332672*j

theorem wallet (j : ℕ) : stock (donor j)=2^65*(donor j) := by
  have h : donor j=273737926450+990677827584*(63128811207008+68630377364883*j) := by unfold donor <;> omega
  rw [h]
  exact selected_stock _

theorem witness (j : ℕ) : Witness (source (parameter j)) := by
  refine ⟨donor j,by dsimp [donor] <;> omega,by dsimp [donor] <;> omega,?_,Or.inl ⟨?_,?_⟩⟩
  · rw [wallet]; dsimp [donor,source,parameter] <;> omega
  · refine ⟨65,4,?_⟩
    have hs : source (parameter j)=2101229081314238717398675703602+2284347543117575620391199571968*j := by dsimp [source,parameter] <;> omega
    have hd : donor j=62540313544519432094435122+67990593154112416930332672*j := by dsimp [donor] <;> omega
    rw [hs,hd]
    exact (sound 65 2101229081314238717398675703602 2284347543117575620391199571968 35178926368792180553119757 38244708649188234523312128 (by decide +kernel) j).trans
      (sound 4 62540313544519432094435122 67990593154112416930332672 35178926368792180553119757 38244708649188234523312128 (by decide +kernel) j).symm
  · refine ⟨61,0,?_⟩
    have hs : 9*source (parameter j)-1=18911061731828148456588081332417+20559127888058180583520796147712*j := by dsimp [source,parameter] <;> omega
    have hd : 9*donor j-1=562862821900674888849916097+611915338387011752372994048*j := by dsimp [donor] <;> omega
    rw [hs,hd]
    exact (sound 61 18911061731828148456588081332417 20559127888058180583520796147712 562862821900674888849916097 611915338387011752372994048 (by decide +kernel) j).trans
      (sound 0 562862821900674888849916097 611915338387011752372994048 562862821900674888849916097 611915338387011752372994048 (by decide +kernel) j).symm

theorem original (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (parameter j))) :
    ThreeLowPairRank.Q P (buyer (parameter j)) :=
  Row314Exact31ChargeBuyer.original_of_witness _ (witness j) inv prior

theorem at_reading (t : ℕ)
    (reading : Row314CofactorCharge.reading 4036138705162619529490 39 21 4045489162954 42 0 (buyer t))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer t)) :
    ThreeLowPairRank.Q P (buyer t) := by
  have ht : ∃ j : ℕ, t=4045489162954+4398046511104*j := by
    simpa only [buyer,Row314CofactorCharge.stride,pow_zero,mul_one,
      show (2 : ℕ)^39 * 3^21 = 5750639988671212683264 by norm_num,
      show (2 : ℕ)^42 = 4398046511104 by norm_num] using
      (Row314CofactorCharge.decode 4036138705162619529490 39 21 t 4045489162954 42 0).mp reading
  obtain ⟨j,rfl⟩ := ht
  exact original j inv prior

#print axioms wallet
#print axioms witness
#print axioms original
#print axioms at_reading
end CollatzConjecture.Row314Exact31PairedSource
