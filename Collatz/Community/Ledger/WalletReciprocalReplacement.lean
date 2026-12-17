import Collatz.Community.Ledger.WalletFiveEqualRank
namespace CollatzConjecture.WalletReciprocalReplacement
open WalletFiveEqualRank
open private bottom_data target2 from Collatz.Community.Ledger.TriplingNineStackedThree
private theorem label {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) :=by
  induction k generalizing n with
  | zero=>rfl
  | succ k ih=> simpa [Function.iterate_succ_apply] using (hp n).trans (ih (shortcutStep n))
private theorem lift (b s j p v t : ℕ) (hs : s=2^j*v)
    (h : shortcutStep^[j] b=p) :
    shortcutStep^[j] (b+s*t)=p+shortcutSlope j b*v*t :=by
  rw [hs,Nat.mul_assoc,shortcutIterate_add_pow,h,Nat.mul_assoc]
private theorem pay {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {b d i j m n : ℕ} (below : TriplingAgreementBelowWith W P b)
    (pos : 0<d) (unit : d%9=1) (cheap : W d<W b)
    (lo : shortcutStep^[i] b=shortcutStep^[j] d)
    (up : shortcutStep^[m] (9*b-1)=shortcutStep^[n] (9*d-1)) : Q P b :=by
  have lh: P b ↔ P d := (label hp i b).trans (lo ▸ (label hp j d).symm)
  have uh: P (9*b-1) ↔ P (9*d-1) :=
    (label hp m (9*b-1)).trans (up ▸ (label hp n (9*d-1)).symm)
  exact lh.trans ((below d pos unit cheap).trans uh.symm)
theorem pivot235 {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (327160+2473901162496*t)) : Q P (327160+2473901162496*t) :=by
  apply pay (d:=(124363+940369969152*t)) (i:=22) (j:=0) (m:=38) (n:=16) hp below (by omega) (by omega)
  · rw [price (b:=(124363+940369969152*t)) (Or.inl (Or.inr (Or.inl (by omega)))),price (b:=(327160+2473901162496*t)) (Or.inr (Or.inl (by omega)))];omega
  · rw [lift 327160 2473901162496 22 124363 589824 t (by decide) (by decide +kernel),lift 124363 940369969152 0 124363 940369969152 t (by decide) (by decide +kernel),show shortcutSlope 22 327160=1594323 by decide +kernel,show shortcutSlope 0 124363=1 by decide +kernel]
  · rw [show 9*(327160+2473901162496*t)-1=(2944439+22265110462464*t) by omega,show 9*(124363+940369969152*t)-1=(1119266+8463329722368*t) by omega]
    rw [lift 2944439 22265110462464 38 4151 81 t (by decide) (by decide +kernel),lift 1119266 8463329722368 16 4151 129140163 t (by decide) (by decide +kernel),show shortcutSlope 38 2944439=387420489 by decide +kernel,show shortcutSlope 16 1119266=243 by decide +kernel]
theorem pivot314 {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (48466+10625324586456701730816*t)) : Q P (48466+10625324586456701730816*t) :=by
  apply pay (d:=(18676+4093961476309876998144*t)) (i:=44) (j:=3) (m:=70) (n:=29) hp below (by omega) (by omega)
  · rw [price (b:=(18676+4093961476309876998144*t)) (Or.inl (Or.inl (by omega))),price (b:=(48466+10625324586456701730816*t)) (Or.inl (Or.inr (Or.inr (by omega))))];omega
  · rw [lift 48466 10625324586456701730816 44 7004 603979776 t (by decide) (by decide +kernel),lift 18676 4093961476309876998144 3 7004 511745184538734624768 t (by decide) (by decide +kernel),show shortcutSlope 44 48466=2541865828329 by decide +kernel,show shortcutSlope 3 18676=3 by decide +kernel]
  · rw [show 9*(48466+10625324586456701730816*t)-1=(436193+95627921278110315577344*t) by omega,show 9*(18676+4093961476309876998144*t)-1=(168083+36845653286788892983296*t) by omega]
    rw [lift 436193 95627921278110315577344 70 4493 81 t (by decide) (by decide +kernel),lift 168083 36845653286788892983296 29 4493 68630377364883 t (by decide) (by decide +kernel),show shortcutSlope 70 436193=12157665459056928801 by decide +kernel,show shortcutSlope 29 168083=14348907 by decide +kernel]
theorem new235 {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (65458+147456*t)) : Q P (65458+147456*t) :=by
  apply pay (d:=(6904+15552*t)) (i:=8) (j:=0) (m:=13) (n:=5) hp below (by omega) (by omega)
  · rw [price (b:=(6904+15552*t)) (Or.inr (Or.inl (by omega))),price (b:=(65458+147456*t)) (Or.inl (Or.inr (Or.inr (by omega))))];omega
  · rw [lift 65458 147456 8 6904 576 t (by decide) (by decide +kernel),lift 6904 15552 0 6904 15552 t (by decide) (by decide +kernel),show shortcutSlope 8 65458=27 by decide +kernel,show shortcutSlope 0 6904=1 by decide +kernel]
  · rw [show 9*(65458+147456*t)-1=(589121+1327104*t) by omega,show 9*(6904+15552*t)-1=(62135+139968*t) by omega]
    rw [lift 589121 1327104 13 52427 162 t (by decide) (by decide +kernel),lift 62135 139968 5 52427 4374 t (by decide) (by decide +kernel),show shortcutSlope 13 589121=729 by decide +kernel,show shortcutSlope 5 62135=27 by decide +kernel]
theorem new235_was_overpriced (t : ℕ) :
    TriplingNineStackedThree.rank (65458+147456*t)<TriplingNineStackedThree.rank (6904+15552*t) :=by
  have hb : TriplingNineStackedThree.Bottom (65458+147456*t) := Or.inr (Or.inr (by omega))
  obtain ⟨fb,_,tb⟩:= bottom_data _ hb
  obtain ⟨fd,_,td⟩:= target2 _ (by omega : (6904+15552*t)%576=568)
  rw [TriplingNineStackedThree.rank,ite_eq_left fb,tb,TriplingNineStackedThree.rank,ite_eq_left fd,td]
  norm_num [TriplingNineStackedThree.weight] <;> omega
theorem cycle_new235 {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (9669970+10133099161583616*t)) : Q P (9669970+10133099161583616*t) :=by
  apply pay (d:=(40888+42845606719488*t)) (i:=38) (j:=0) (m:=50) (n:=12) hp below (by omega) (by omega)
  · rw [price (b:=(40888+42845606719488*t)) (Or.inr (Or.inl (by omega))),price (b:=(9669970+10133099161583616*t)) (Or.inl (Or.inr (Or.inr (by omega))))];omega
  · rw [lift 9669970 10133099161583616 38 40888 36864 t (by decide) (by decide +kernel),lift 40888 42845606719488 0 40888 42845606719488 t (by decide) (by decide +kernel),show shortcutSlope 38 9669970=1162261467 by decide +kernel,show shortcutSlope 0 40888=1 by decide +kernel]
  · rw [show 9*(9669970+10133099161583616*t)-1=(87029729+91197892454252544*t) by omega,show 9*(40888+42845606719488*t)-1=(367991+385610460475392*t) by omega]
    rw [lift 87029729 91197892454252544 50 65495 81 t (by decide) (by decide +kernel),lift 367991 385610460475392 12 65495 94143178827 t (by decide) (by decide +kernel),show shortcutSlope 50 87029729=847288609443 by decide +kernel,show shortcutSlope 12 367991=729 by decide +kernel]
theorem cycle_new235_was_overpriced (t : ℕ) :
    TriplingNineStackedThree.rank (9669970+10133099161583616*t)<TriplingNineStackedThree.rank (40888+42845606719488*t) :=by
  have hb : TriplingNineStackedThree.Bottom (9669970+10133099161583616*t) := Or.inr (Or.inr (by omega))
  obtain ⟨fb,_,tb⟩:= bottom_data _ hb
  obtain ⟨fd,_,td⟩:= target2 _ (by omega : (40888+42845606719488*t)%576=568)
  rw [TriplingNineStackedThree.rank,ite_eq_left fb,tb,TriplingNineStackedThree.rank,ite_eq_left fd,td]
  norm_num [TriplingNineStackedThree.weight] <;> omega
#print axioms pivot235
#print axioms pivot314
#print axioms new235
#print axioms cycle_new235
end CollatzConjecture.WalletReciprocalReplacement
