import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Community.Ledger.TriplingWidthOnePhaseOneEight
import Collatz.Community.Ledger.TriplingJointClock26Width150

set_option maxRecDepth 12000
namespace CollatzConjecture.TriplingWidthOnePhaseOneTail

open Function TriplingAffineRoute
set_option maxHeartbeats 1400000

private def trace : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, x, s => (x,s)
  | h+1, x, s => if x%2=0 then trace h (x/2) s else trace h ((3*x+1)/2) (3*s)

private theorem trace_eq (h x s : ℕ) :
    trace h x s = (shortcutStep^[h] x,shortcutSlope h x*s) := by
  induction h generalizing x s with
  | zero => simp [trace,shortcutSlope]
  | succ h ih => by_cases he : x%2=0 <;>
      simp [trace,ih,iterate_succ_apply,shortcutSlope,shortcutStep,
        Nat.even_iff,he,Nat.mul_assoc,Nat.mul_left_comm]

private theorem replay (a s h k : ℕ) (div : 2^h ∣ s) :
    shortcutStep^[h] (a+s*k) =
      shortcutStep^[h] a + (shortcutSlope h a*(s/2^h))*k := by
  rw [show a+s*k=a+2^h*((s/2^h)*k) by rw [←Nat.mul_assoc,Nat.mul_div_cancel' div],
      shortcutIterate_add_pow,Nat.mul_assoc]

private theorem join {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (a s h b t l k : ℕ)
    (row : s%2^h=0 ∧ t%2^l=0 ∧ trace h a (s/2^h) = trace l b (t/2^l)) :
    P (a+s*k) ↔ P (b+t*k) := by
  have lab (x m : ℕ) : P x ↔ P (shortcutStep^[m] x) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
  obtain ⟨hu,hv,e⟩ := row
  simp only [trace_eq,Prod.mk.injEq] at e
  have meet : shortcutStep^[h] (a+s*k) = shortcutStep^[l] (b+t*k) := by
    rw [replay _ _ _ _ (Nat.dvd_of_mod_eq_zero hu),
        replay _ _ _ _ (Nat.dvd_of_mod_eq_zero hv),e.1,e.2]
  exact (lab _ h).trans (meet ▸ (lab _ l).symm)


theorem secondary_even {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {u v w : ℕ} (hv : Odd v)
    (shape : 81*u=1+8*v) (width : 3*v+1=512*w)
    (cover : w%4=2 ∨ w%16=8 ∨ 32 ∣ w)
    (below : TriplingAgreementBelowWith W P (2*u)) : P (2*u) ↔ P (9*(2*u)-1) := by
  have rank := (extendedTriplingWeight_ge (2*u)).trans (hw.1 _)
  have small (x : ℕ) (hx : 0<x) (hlt : 38*x<2*u) : P x ↔ P 1 :=
    TriplingInitialInterval38.initial_interval hp hw below hx (hlt.trans_le rank)
  have mass : 243*u+5=4096*w := by omega
  apply (triplingAgreement_iff_lowClockSecondaryWidthOne hp (d:=1) (δ:=1) (g:=3) (s:=8)
    (by decide) (by decide) (by decide) (by decide) hv shape width (by decide) (by decide)).mpr
  rcases cover with h|h|⟨i,hi⟩
  · let i := w/4
    have a := join hp 5 8 3 2 4 2 i (by decide)
    rwa [show 5+8*i=1+2*w by dsimp[i];omega,show 2+4*i=w by dsimp[i];omega] at a
  · let i := w/16
    have a := join hp 17 32 5 5 9 0 i (by decide)
    have b := join hp 8 16 1 4 8 0 i (by decide)
    rw [show 1+2*w=17+32*i by dsimp[i];omega,show w=8+16*i by dsimp[i];omega]
    have e : w=8+16*i := by dsimp[i];omega
    exact a.trans ((small _ (by omega) (by omega)).trans ((small _ (by omega) (by omega)).symm.trans b.symm))
  · have a := join hp 1 64 6 1 27 0 i (by decide)
    have b := join hp 0 32 1 0 16 0 i (by decide)
    rw [show 1+2*w=1+64*i by omega,show w=0+32*i by omega]
    exact a.trans ((small _ (by omega) (by omega)).trans ((small _ (by omega) (by omega)).symm.trans b.symm))
private theorem light_two {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {c : ℕ}
    (h2 : c%4=2) (h1 : c%4782969≠1) (hm : c%4782969≠4782952) : W c ≤ c := by
  apply hw.2.2 _ _ (Or.inl (by omega)) (by omega)
  simp only [extendedTriplingWeight]
  split_ifs <;> omega


private theorem even_param (u v w z : ℕ) (hz : w=z+z) (hb : (2*u)%9=1)
    (shape : 81*u=1+8*v) (width : 3*v+1=512*w) :
    w=3992+4374*(z/2187) ∧ 2*u=134578+147456*(z/2187) := by
  have urem : u%9=5 := by
    have hu := Nat.mod_lt u (by decide : 0<9)
    have h : (2*(u%9))%9=1 := by rwa [Nat.mul_mod_mod]
    clear hb width shape hz
    omega
  have qu := Nat.mod_add_div u 9
  rw [urem] at qu
  have eq : z+2187*(221*z)=1996+2187*(59*(u/9)+32) := by
    linarith only [shape,width,hz,qu]
  have zr := congrArg (fun m : ℕ => m%2187) eq
  simp only [Nat.add_mul_mod_self_left] at zr
  change z%2187=1996 at zr
  have qz := Nat.mod_add_div z 2187
  rw [zr] at qz
  constructor <;> linarith only [qz,shape,width,hz]

theorem even_negative (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (70979259826+78364164096*j)) :
    P (2495364603+2754990144*j) ↔ P (1403642589+1549681956*j) := by
  let c := 31546337698+34828517376*j
  have price : W c ≤ c := light_sound hw (c:=(31546337698,34828517376)) (by decide) j
  have g := below c (by dsimp [c]; omega) (by dsimp [c]; omega) (price.trans_lt
    ((show c < 70979259826+78364164096*j by dsimp [c]; omega).trans_le
      ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  have left := join hp 2495364603 2754990144 4 31546337698 34828517376 14 j (by decide)
  have right := join hp 283917039281 313456656384 15 1403642589 1549681956 1 j (by decide)
  rw [show 9*c-1=283917039281+313456656384*j by dsimp [c]; omega] at g
  exact left.trans (g.trans right)

private theorem rare_indices (j w : ℕ) (hw : w=1485742442+2324522934*j)
    (res : ¬(w%4=2 ∨ w%16=8 ∨ 32 ∣ w)) : j%4=3 ∨ j%16=9 := by
  have decomp := Nat.mod_add_div j 16
  have small := Nat.mod_lt j (by decide : 0<16)
  generalize h : j%16=q at decomp small ⊢
  interval_cases q <;> omega

theorem even_two_join (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (285179743666+313456656384*j)) :
    P (19033450301+20920706406*j) ↔ P (2114827811+2324522934*j) := by
  have gate (a s : ℕ) (light' : light (a,s)=true) (pos : 0<a+s*j)
      (adm : (a+s*j)%9=1) (cost : a+s*j<285179743666+313456656384*j) :
      P (a+s*j) ↔ P (9*(a+s*j)-1) := by
    have le : W (a+s*j) ≤ a+s*j := light_sound hw light' j
    exact below _ pos adm (le.trans_lt (cost.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  have l0 := join hp 19033450301 20920706406 0 240620408738 264479053824 10 j (by decide)
  have g1 := gate 26735600971 29386561536 (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(26735600971+29386561536*j)-1=240620408738+264479053824*j by omega] at g1
  have l2 := join hp 26735600971 29386561536 4 120310204373 132239526912 3 j (by decide)
  have g3 := gate 13367800486 14693280768 (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(13367800486+14693280768*j)-1=120310204373+132239526912*j by omega] at g3
  have l4 := join hp 13367800486 14693280768 5 7418179576 8153726976 20 j (by decide)
  have g5 := gate 7418179576 8153726976 (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(7418179576+8153726976*j)-1=66763616183+73383542784*j by omega] at g5
  have l6 := join hp 66763616183 73383542784 24 2114827811 2324522934 0 j (by decide)
  exact l0.trans (g1.symm.trans (l2.trans (g3.symm.trans (l4.trans (g5.trans (l6))))))


theorem even_four_join (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (755364728242+1253826625536*j)) :
    P (37810882433+62762119218*j) ↔ P (1400403053+2324522934*j) := by
  have gate (a s : ℕ) (light' : light (a,s)=true) (pos : 0<a+s*j)
      (adm : (a+s*j)%9=1) (cost : a+s*j<755364728242+1253826625536*j) :
      P (a+s*j) ↔ P (9*(a+s*j)-1) := by
    have le : W (a+s*j) ≤ a+s*j := light_sound hw light' j
    exact below _ pos adm (le.trans_lt (cost.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  have l0 := join hp 37810882433 62762119218 0 637338989474 1057916215296 12 j (by decide)
  have g1 := gate 70815443275 117546246144 (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(70815443275+117546246144*j)-1=637338989474+1057916215296*j by omega] at g1
  have l2 := join hp 70815443275 117546246144 8 9958421710 16529940864 2 j (by decide)
  have g3 := gate 9958421710 16529940864 (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(9958421710+16529940864*j)-1=89625795389+148769467776*j by omega] at g3
  have l4 := join hp 89625795389 148769467776 3 70815443266 117546246144 9 j (by decide)
  have g5 := gate 70815443266 117546246144 (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(70815443266+117546246144*j)-1=637338989393+1057916215296*j by omega] at g5
  have l6 := join hp 637338989393 1057916215296 6 268877386151 446308403328 0 j (by decide)
  have g7 := gate 29875265128 49589822592 (by decide) (by omega) (by omega) (by omega)
  rw [show 9*(29875265128+49589822592*j)-1=268877386151+446308403328*j by omega] at g7
  have l8 := join hp 29875265128 49589822592 6 1400403053 2324522934 0 j (by decide)
  exact l0.trans (g1.symm.trans (l2.trans (g3.trans (l4.trans (g5.trans (l6.trans (g7.symm.trans (l8))))))))


private theorem hard_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (k : ℕ)
    (res : ¬((3992+4374*k)%4=2 ∨ (3992+4374*k)%16=8 ∨ 32 ∣ 3992+4374*k))
    (below : TriplingAgreementBelowWith W P (134578+147456*k))
    (two : ∀ m, TriplingAgreementBelowWith W P (285179743666+313456656384*m) →
      (P (19033450301+20920706406*m) ↔ P (2114827811+2324522934*m)))
    (four : ∀ m, TriplingAgreementBelowWith W P (755364728242+1253826625536*m) →
      (P (37810882433+62762119218*m) ↔ P (1400403053+2324522934*m))) :
    P (1+2*(3992+4374*k)) ↔ P (3992+4374*k) := by
  let c := 16822+18432*k
  rw [show 1+2*(3992+4374*k)=7985+8748*k by omega]
  by_cases h1 : c%4782969=1
  · let j := k/531441
    have ek : k=339675+531441*j := by dsimp[c,j] at *;omega
    have er : 3992+4374*k=1485742442+2324522934*j := by omega
    rcases rare_indices j _ er res with e|e
    · let m := j/4
      have em : j=3+4*m := by dsimp[m];omega
      have eB : 134578+147456*k=285179743666+313456656384*m := by omega
      rw [eB] at below
      have g := two m below
      have up := join hp 16918622489 18596183472 3 19033450301 20920706406 0 m (by decide)
      have lo := join hp 8459311244 9298091736 2 2114827811 2324522934 0 m (by decide)
      rw [show 7985+8748*k=16918622489+18596183472*m by omega,
          show 3992+4374*k=8459311244+9298091736*m by omega]
      exact up.trans (g.trans lo.symm)
    · let m := j/16
      have em : j=9+16*m := by dsimp[m];omega
      have eB : 134578+147456*k=755364728242+1253826625536*m := by omega
      rw [eB] at below
      have g := four m below
      have up := join hp 44812897697 74384733888 5 37810882433 62762119218 0 m (by decide)
      have lo := join hp 22406448848 37192366944 4 1400403053 2324522934 0 m (by decide)
      rw [show 7985+8748*k=44812897697+74384733888*m by omega,
          show 3992+4374*k=22406448848+37192366944*m by omega]
      exact up.trans (g.trans lo.symm)
  · by_cases hm : c%4782969=4782952
    · let j := k/531441
      have ek : k=481358+531441*j := by dsimp[c,j] at *;omega
      have eB : 134578+147456*k=70979259826+78364164096*j := by omega
      have eu : 4731+5184*k=2495364603+2754990144*j := by omega
      have el : 2661+2916*k=1403642589+1549681956*j := by omega
      have l := join hp 2661 2916 1 3992 4374 0 k (by decide)
      have r := join hp 4731 5184 4 7985 8748 0 k (by decide)
      rw [eB] at below
      rw [eu] at r
      rw [el] at l
      exact r.symm.trans ((even_negative P hp hw j below).trans l)
    · have price := light_two hw (c:=c) (by dsimp [c];omega) h1 hm
      have rank := (extendedTriplingWeight_ge (134578+147456*k)).trans (hw.1 _)
      have gate := below c (by dsimp[c];omega) (by dsimp[c];omega) (price.trans_lt
        (lt_of_lt_of_le (by dsimp[c];omega : c<134578+147456*k) rank))
      have l := join hp 16822 18432 9 7985 8748 0 k (by decide)
      have r := join hp 151397 165888 10 3992 4374 0 k (by decide)
      rw [show 151397+165888*k=9*c-1 by dsimp[c];omega] at r
      exact l.symm.trans (gate.trans r)

/-- All secondary widths at least eight on the admitted depth-one,
phase-one clock-three family. No oddness condition is imposed on the quotient w. -/
theorem agreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {u v w : ℕ}
    (hv : Odd v) (hb : (2*u)%9=1) (shape : 81*u=1+8*v) (width : 3*v+1=512*w)
    (below : TriplingAgreementBelowWith W P (2*u)) : P (2*u) ↔ P (9*(2*u)-1) := by
  rcases Nat.even_or_odd w with hwe|hwo
  · by_cases cover : w%4=2 ∨ w%16=8 ∨ 32 ∣ w
    · exact secondary_even hp hw hv shape width cover below
    · obtain ⟨z,hz⟩ := hwe
      have data := even_param _ _ _ z hz hb shape width
      rw [data.2] at below
      rw [data.1] at cover
      have h := hard_labels hp hw (z/2187) cover below (even_two_join P hp hw) (even_four_join P hp hw)
      rw [← data.1] at h
      exact (triplingAgreement_iff_lowClockSecondaryWidthOne hp (d:=1) (δ:=1) (g:=3) (s:=8)
        (by decide) (by decide) (by decide) (by decide) hv shape width (by decide) (by decide)).mpr h
  · exact TriplingWidthOnePhaseOneEight.agreement hp hw hv hwo hb shape width below

#print axioms agreement
end CollatzConjecture.TriplingWidthOnePhaseOneTail
