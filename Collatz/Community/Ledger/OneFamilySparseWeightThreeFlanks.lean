import Collatz.Community.Ledger.HeightOneWeightThreeDivisors
import Collatz.Community.Ledger.OneFamilySparseMaximumIssuers

namespace CollatzConjecture.OneFamilySparseWeightThreeFlanks
open Function OneFamilyChainEndToEnd TriplingOneFamilySparseRequests
open HeightOneWeightThreeDivisors (G H signed_reading)
open private move row from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open private price from Collatz.Community.Ledger.OneFamilySparseMaximumIssuers

/-- The one endpoint whose payment suffices, using the exact integer coefficient quotient. -/
noncomputable def selected (F : ℕ) : ℕ :=
  if F%2=1 then (F-1)/2 else if (H F/G F)%5=4 then 2*F-1 else F/2-1

private theorem splitOdd (n : ℕ) (hn : 0<n) : ∃ a w : ℕ, n=2^a*w ∧ w%2=1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n%2=0
    · obtain ⟨e,w,d,v⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨e+1,w,?_,v⟩
      rw [show 2^(e+1)*w=2*(2^e*w) by rw [pow_succ]; ring,← d]
      omega
    · exact ⟨0,n,by simp,by omega⟩

private theorem evenEdge (n : ℕ) (hn : 0<n) : shortcutStep (2*n-1)=3*n-1 := by
  simp only [shortcutStep,Nat.even_iff]; split <;> omega

-- The odd-prefix and two-step identities are the physical proof of Row314Exact62FourReadings.expand_contact.
private theorem step_even (n : ℕ) : shortcutStep (2*n)=n := by
  have even : Even (2*n) := ⟨n,by omega⟩
  simp [shortcutStep,even]

private theorem step_odd (n : ℕ) : shortcutStep (2*n+1)=3*n+2 := by
  have odd : ¬Even (2*n+1) := by rintro ⟨r,hr⟩; omega
  simp [shortcutStep,odd]
  omega

private theorem odd_prefix (a w : ℕ) (pos : 0 < w) :
    shortcutStep^[a] (2^a*w-1)=3^a*w-1 := by
  induction a generalizing w with
  | zero => simp
  | succ a ih =>
    have p : 0 < 2^a*w := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) pos
    have start : 2^(a+1)*w-1=2*(2^a*w-1)+1 := by
      rw [show 2^(a+1)*w = 2*(2^a*w) by rw [pow_succ]; ring]; omega
    have next : 3*(2^a*w-1)+2=2^a*(3*w)-1 := by
      rw [show 2^a*(3*w)=3*(2^a*w) by ring]; omega
    rw [Function.iterate_succ_apply,start,step_odd,next,ih (3*w) (by omega)]
    rw [show 3^(a+1)*w=3^a*(3*w) by rw [pow_succ]; ring]

private theorem two_more (v : ℕ) (phase : v%4=3) :
    shortcutStep^[2] (v-1)=shortcutStep^[2] (3*v-1) := by
  obtain ⟨k,rfl⟩ : ∃ k, v=4*k+3 := ⟨v/4,by omega⟩
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
  rw [show 4*k+3-1=2*(2*k+1) by omega,step_even,step_odd,
    show 3*(4*k+3)-1=2*(2*(3*k+2)) by omega,step_even,step_even]

/-- The four positive readings attach the expanded upper rail at a finite ordinary clock. -/
private theorem positiveContact (a w : ℕ) (odd : w%2=1) (positive : (3^a*w)%4=3) :
    ∃ m n, shortcutStep^[m] (2^a*w-1)=shortcutStep^[n] (3*(2^a*w)-1) := by
  refine ⟨2+a,2+a,?_⟩
  have pos : 0 < w := by omega
  rw [Function.iterate_add_apply,Function.iterate_add_apply,
    show 3*(2^a*w)=2^a*(3*w) by ring,odd_prefix a w pos,odd_prefix a (3*w) (by omega),
    show 3^a*(3*w)=3*(3^a*w) by ring]
  exact two_more _ positive


/-- The signed coefficient chooses a physically connected exit at every positive degree above two. -/
theorem label (F : ℕ) (hf : 2<F) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    P (F-1) ↔ P (selected F) := by
  by_cases odd : F%2=1
  · rw [selected,if_pos odd]
    have even : shortcutStep (F-1)=(F-1)/2 := by simp only [shortcutStep,Nat.even_iff]; split <;> omega
    rw [← even]; exact inv _
  · obtain ⟨e,w,half,wo⟩ := splitOdd (F/2) (by omega)
    have dbl : F=2^(e+1)*w := by rw [show 2^(e+1)*w=2*(2^e*w) by rw [pow_succ]; ring,← half]; omega
    have reading := signed_reading (e+1) w wo
    rw [← dbl] at reading
    have tri : 3^(e+1)*w=3*(3^e*w) := by rw [pow_succ]; ring
    by_cases upper : (H F/G F)%5=4
    · have sign : 3^(e+1)*w%4=3 := by split at reading <;> omega
      obtain ⟨h,k,hit⟩ := positiveContact (e+1) w wo sign
      rw [← dbl] at hit
      rw [selected,if_neg odd,if_pos upper]
      have edge : P (2*F-1) ↔ P (3*F-1) := (evenEdge F (by omega)) ▸ inv (2*F-1)
      exact (move inv hit).trans edge.symm
    · have sign : 3^(e+1)*w%4≠3 := by split at reading <;> omega
      rw [tri] at sign
      have od (j : ℕ) : 3^j%2=1 := by
        induction j with
        | zero => decide
        | succ j ih => rw [pow_succ,Nat.mul_mod,ih]
      have ow : (3^e*w)%2=1 := by rw [Nat.mul_mod,od,wo]
      have leftSign : 3^e*w%4=3 := by omega
      obtain ⟨h,k,hit⟩ := positiveContact e w wo leftSign
      rw [← half] at hit
      rw [selected,if_neg odd,if_neg upper]
      have haveD : F=2*(F/2) := by omega
      have raw : shortcutStep (F-1)=3*(F/2)-1 := by
        calc shortcutStep (F-1) = shortcutStep (2*(F/2)-1) := congrArg (fun x : ℕ => shortcutStep (x-1)) haveD
             _ = _ := evenEdge _ (by omega)
      have edge : P (F-1) ↔ P (3*(F/2)-1) := raw ▸ inv (F-1)
      exact edge.trans (move inv hit).symm

/-- Both cheap half-neighbours and the independently funded expanded neighbour suffice. -/
theorem selected_paid {P : ℕ → Prop} {F B : ℕ} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P B) (positive : 4 ≤ F)
    (budget : 196609*F ≤ 2*B) (upper : P (2*F-1) ↔ P 1) : P (selected F) ↔ P 1 := by
  have lhs : P ((F-1)/2) ↔ P 1 := price inv below (by omega) (by omega)
  have rhs : P (F/2-1) ↔ P 1 := price inv below (by omega) (by omega)
  unfold selected
  split
  · exact lhs
  · split
    · exact upper
    · exact rhs

/-- The physical upper of the original 18808 buyer is priced by the one coefficient-selected input. -/
theorem original18808 (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(10+16*j))) :
    Q P (326743752981898+253613523861504*(10+16*j)) := by
  let t := 10+16*j
  let F := 22140029967+31381059609*j
  have low : P (326743752981898+253613523861504*t) ↔ P 1 :=
    (move inv ((row 326743752981898 253613523861504 24 4732533215 3673320192 t (by decide) (by decide +kernel)).trans
      (row 1402232063 1088391168 3 4732533215 3673320192 t (by decide) (by decide +kernel)).symm)).trans
      (price inv below (by omega) (by dsimp [t]; omega))
  have other : P (2*F-1) ↔ P (13821911711+19591041024*j) := by
    rw [show 2*F-1=44280059933+62762119218*j by dsimp [F]; omega]
    exact move inv ((row 44280059933 62762119218 0 44280059933 62762119218 j (by decide) (by decide +kernel)).trans
      (row 13821911711 19591041024 11 44280059933 62762119218 j (by decide) (by decide +kernel)).symm)
  have paid := selected_paid inv below (F:=F) (by dsimp [F]; omega)
    (by dsimp [F]; omega) (other.trans (price inv below (by omega) (by omega)))
  have target := (label F (by dsimp [F]; omega) inv).trans paid
  change P (326743752981898+253613523861504*t) ↔ P (9*(326743752981898+253613523861504*t)-1)
  have raw : P (9*(326743752981898+253613523861504*t)-1) ↔ P (F-1) := by
    rw [show 9*(326743752981898+253613523861504*t)-1=25765910924372441+36520347436056576*j by dsimp [t]; omega,
        show F-1=22140029966+31381059609*j by dsimp [F]; omega]
    exact move inv ((row 25765910924372441 36520347436056576 36 22140029966 31381059609 j (by decide) (by decide +kernel)).trans
      (row 22140029966 31381059609 0 22140029966 31381059609 j (by decide) (by decide +kernel)).symm)
  exact low.trans (raw.trans target).symm

#print axioms label
#print axioms original18808
end CollatzConjecture.OneFamilySparseWeightThreeFlanks
