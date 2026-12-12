import Collatz.Community.Ledger.Row314DirectFullLocalization
import Collatz.Community.Ledger.Row314OppositeAnchorSixDonor
import Collatz.Community.Ledger.Row314Ray40Price

namespace CollatzConjecture.Row314Ray29Transfer
open ThreeHeightSixGateCertificates
open Row314OppositeAnchorSixDonor (miss)
open Row314TwoFamilyIndependentOne (SixDonor)
open Row314DirectShieldCrossings (Root)
open Row314CarrySix (Edge)
set_option maxRecDepth 70000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

abbrev B (t : ℕ) := 5004055690642 + 2972033482752*t
abbrev D (t : ℕ) := 610846642 + 362797056*t

theorem no_terminal (h t : ℕ) : ¬ Row314CostedPointed.terminal h (B t) := by
  rintro ⟨z,sel,used,_⟩
  have eq : B t = Root.row29.buyer t := by
    simp only [B,Root.buyer,Root.p,Root.seed,Root.stride]
    omega
  have hit : Row314DirectFullGroups.Hit (B t) := by
    rw [eq]
    apply (Row314DirectFullLocalization.classified .row29 t).resolve_left
    rintro ⟨s,mem,_⟩
    change s ∈ ([] : List Row314GraphModularAvoid.Ray) at mem
    simp at mem
  exact Row314DirectFullAudit.safe used (Row314DirectFullSelected.pick_safe _ sel) hit

theorem no_interior {t a : ℕ} : ¬Row314ConditionalInterior.Transition a (B t) := by
  rintro ⟨_,f,rs,reg,r,mem,u,_,eqn⟩
  have ok : ∀ r ∈ rs, 5004055690642 % Nat.gcd r.gate.form.slope 2972033482752 ≠
      r.gate.form.constant % Nat.gcd r.gate.form.slope 2972033482752 := by
    cases reg <;> decide +kernel
  exact miss (ok r mem) eqn

theorem only_caller {t b : ℕ} (edge : Edge b (B t)) : b = D t := by
  obtain ⟨f,gs,reg,g,mem,u,hb,eqn⟩ := edge
  have ok : ∀ g ∈ gs, 5004055690642 % Nat.gcd g.form.slope 2972033482752 ≠
      g.form.constant % Nat.gcd g.form.slope 2972033482752 ∨
      (f = ⟨586162,373248⟩ ∧ g.form = ⟨4801838482,3057647616⟩) := by
    cases reg <;> decide +kernel
  rcases ok g mem with sep|⟨hf,hg⟩
  · exact (miss sep eqn).elim
  rw [hb,hf]
  rw [hg] at eqn
  change 5004055690642 + 2972033482752*t = 4801838482+3057647616*u at eqn
  change 586162+373248*u = 610846642+362797056*t
  omega

theorem caller (t : ℕ) : Edge (D t) (B t) := by
  refine ⟨_,_,.b81_46,Row314FootRank.b81_46[16]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),1635+972*t,?_,?_⟩
  · change D t = 586162+373248*(1635+972*t)
    unfold D
    omega
  · change B t = 4801838482+3057647616*(1635+972*t)
    unfold B
    omega

theorem no_six {t a : ℕ} : ¬Edge a (D t) := by
  rintro ⟨f,gs,reg,g,mem,u,_,eqn⟩
  have ok : ∀ g ∈ gs, 610846642 % Nat.gcd g.form.slope 362797056 ≠
      g.form.constant % Nat.gcd g.form.slope 362797056 := by
    cases reg <;> decide +kernel
  exact miss (ok g mem) eqn

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open private replay Legal from Collatz.Community.Ledger.Row314FootCore

def Available (b c : ℕ) : Prop :=
  Live c ∧ c%4608=946 ∧ SixDonor c ∧ (∀ u,c≠D u) ∧
    (¬ Row314Ray40Price.Lender c) ∧ 2^94*c < 2^122*b

/-- The spare 622 is important. Equality of the two slopes suffices. -/
theorem incoming (t : ℕ) : 2^122*B t < 2^135*D t := by
  unfold B D
  omega

private def gates : List Gate := [
    ⟨⟨345490218921522610,205195258022068224⟩,48,false⟩,
    ⟨⟨18656471821762221490,11080543933191684096⟩,49,false⟩,
    ⟨⟨5527843502744361394,3283124128353091584⟩,52,false⟩,
    ⟨⟨12437647881174813106,7387029288794456064⟩,50,true⟩,
    ⟨⟨12437647881174799282,7387029288794456064⟩,50,false⟩,
    ⟨⟨2332058977720273330,1385067991648960512⟩,46,true⟩,
    ⟨⟨132668244065860900786,78794979080474198016⟩,55,false⟩,
    ⟨⟨149251774574093406130,88644351465533472768⟩,52,true⟩,
    ⟨⟨298503549148191294898,177288702931066945536⟩,53,true⟩,
    ⟨⟨1194014196592763932594,709154811724267782144⟩,55,false⟩,
    ⟨⟨1036470656764552114,615585774066204672⟩,48,true⟩]

private theorem checked : Legal ⟨5004055690642,2972033482752⟩ 24 gates := by
  decide +kernel

/-- The original gate at position 12 could demand the newly expensive
incoming caller. The four substituted tickets here miss both incoming
families on their entire progressions. -/
theorem available (t : ℕ) (g : Gate) (mem : g∈gates) :
    Available (B t) (value g.form t) := by
  simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change Available (B t) (345490218921522610+205195258022068224*t)
    refine ⟨ThreeRow224Price.live_of_cheap
      (safe_at (f:=⟨345490218921522610,205195258022068224⟩) (by decide +kernel) t).1
      (Or.inr (by change (345490218921522610+205195258022068224*t)%288=82; omega)), by omega,?_,?_,?_,by unfold B; omega⟩
    · refine ⟨by omega,_,.breplace729_167,Row314IndependentOwnOne.replace729_167[0]'(by decide +kernel),
        List.getElem_mem (by decide +kernel),11917141+7077888*t,?_⟩
      change 345490218921522610+205195258022068224*t=35637982642+28991029248*(11917141+7077888*t)
      omega
    · intro u
      exact miss (w:=t) (t:=u) (by decide +kernel : 345490218921522610 % Nat.gcd 362797056 205195258022068224 ≠
        610846642 % Nat.gcd 362797056 205195258022068224)
    · rintro ⟨u,eq⟩
      exact miss (w:=t) (t:=u) (by decide +kernel : 345490218921522610 % Nat.gcd 5804752896 205195258022068224 ≠
        7422300082 % Nat.gcd 5804752896 205195258022068224) eq
  · change Available (B t) (18656471821762221490+11080543933191684096*t)
    refine ⟨ThreeRow224Price.live_of_cheap
      (safe_at (f:=⟨18656471821762221490,11080543933191684096⟩) (by decide +kernel) t).1
      (Or.inr (by change (18656471821762221490+11080543933191684096*t)%288=82; omega)), by omega,?_,?_,?_,by unfold B; omega⟩
    · refine ⟨by omega,_,.breplace729_167,Row314IndependentOwnOne.replace729_167[1]'(by decide +kernel),
        List.getElem_mem (by decide +kernel),11917141+7077888*t,?_⟩
      change 18656471821762221490+11080543933191684096*t=1924451063218+1565515579392*(11917141+7077888*t)
      omega
    · intro u
      exact miss (w:=t) (t:=u) (by decide +kernel : 18656471821762221490 % Nat.gcd 362797056 11080543933191684096 ≠
        610846642 % Nat.gcd 362797056 11080543933191684096)
    · rintro ⟨u,eq⟩
      exact miss (w:=t) (t:=u) (by decide +kernel : 18656471821762221490 % Nat.gcd 5804752896 11080543933191684096 ≠
        7422300082 % Nat.gcd 5804752896 11080543933191684096) eq
  · change Available (B t) (5527843502744361394+3283124128353091584*t)
    refine ⟨ThreeRow224Price.live_of_cheap
      (safe_at (f:=⟨5527843502744361394,3283124128353091584⟩) (by decide +kernel) t).1
      (Or.inr (by change (5527843502744361394+3283124128353091584*t)%288=82; omega)), by omega,?_,?_,?_,by unfold B; omega⟩
    · refine ⟨by omega,_,.breplace729_167,Row314IndependentOwnOne.replace729_167[2]'(by decide +kernel),
        List.getElem_mem (by decide +kernel),11917141+7077888*t,?_⟩
      change 5527843502744361394+3283124128353091584*t=570207721906+463856467968*(11917141+7077888*t)
      omega
    · intro u
      exact miss (w:=t) (t:=u) (by decide +kernel : 5527843502744361394 % Nat.gcd 362797056 3283124128353091584 ≠
        610846642 % Nat.gcd 362797056 3283124128353091584)
    · rintro ⟨u,eq⟩
      exact miss (w:=t) (t:=u) (by decide +kernel : 5527843502744361394 % Nat.gcd 5804752896 3283124128353091584 ≠
        7422300082 % Nat.gcd 5804752896 3283124128353091584) eq
  · change Available (B t) (12437647881174813106+7387029288794456064*t)
    refine ⟨ThreeRow224Price.live_of_cheap
      (safe_at (f:=⟨12437647881174813106,7387029288794456064⟩) (by decide +kernel) t).1
      (Or.inr (by change (12437647881174813106+7387029288794456064*t)%288=82; omega)), by omega,?_,?_,?_,by unfold B; omega⟩
    · refine ⟨by omega,_,.breplace729_167,Row314IndependentOwnOne.replace729_167[3]'(by decide +kernel),
        List.getElem_mem (by decide +kernel),11917141+7077888*t,?_⟩
      change 12437647881174813106+7387029288794456064*t=1282967374258+1043677052928*(11917141+7077888*t)
      omega
    · intro u
      exact miss (w:=t) (t:=u) (by decide +kernel : 12437647881174813106 % Nat.gcd 362797056 7387029288794456064 ≠
        610846642 % Nat.gcd 362797056 7387029288794456064)
    · rintro ⟨u,eq⟩
      exact miss (w:=t) (t:=u) (by decide +kernel : 12437647881174813106 % Nat.gcd 5804752896 7387029288794456064 ≠
        7422300082 % Nat.gcd 5804752896 7387029288794456064) eq
  · change Available (B t) (12437647881174799282+7387029288794456064*t)
    refine ⟨ThreeRow224Price.live_of_cheap
      (safe_at (f:=⟨12437647881174799282,7387029288794456064⟩) (by decide +kernel) t).1
      (Or.inr (by change (12437647881174799282+7387029288794456064*t)%288=82; omega)), by omega,?_,?_,?_,by unfold B; omega⟩
    · refine ⟨by omega,_,.breplace729_167,Row314IndependentOwnOne.replace729_167[4]'(by decide +kernel),
        List.getElem_mem (by decide +kernel),11917141+7077888*t,?_⟩
      change 12437647881174799282+7387029288794456064*t=1282967360434+1043677052928*(11917141+7077888*t)
      omega
    · intro u
      exact miss (w:=t) (t:=u) (by decide +kernel : 12437647881174799282 % Nat.gcd 362797056 7387029288794456064 ≠
        610846642 % Nat.gcd 362797056 7387029288794456064)
    · rintro ⟨u,eq⟩
      exact miss (w:=t) (t:=u) (by decide +kernel : 12437647881174799282 % Nat.gcd 5804752896 7387029288794456064 ≠
        7422300082 % Nat.gcd 5804752896 7387029288794456064) eq
  · change Available (B t) (2332058977720273330+1385067991648960512*t)
    refine ⟨ThreeRow224Price.live_of_cheap
      (safe_at (f:=⟨2332058977720273330,1385067991648960512⟩) (by decide +kernel) t).1
      (Or.inr (by change (2332058977720273330+1385067991648960512*t)%288=82; omega)), by omega,?_,?_,?_,by unfold B; omega⟩
    · refine ⟨by omega,_,.breplace729_167,Row314IndependentOwnOne.replace729_167[7]'(by decide +kernel),
        List.getElem_mem (by decide +kernel),11917141+7077888*t,?_⟩
      change 2332058977720273330+1385067991648960512*t=240556378546+195689447424*(11917141+7077888*t)
      omega
    · intro u
      exact miss (w:=t) (t:=u) (by decide +kernel : 2332058977720273330 % Nat.gcd 362797056 1385067991648960512 ≠
        610846642 % Nat.gcd 362797056 1385067991648960512)
    · rintro ⟨u,eq⟩
      exact miss (w:=t) (t:=u) (by decide +kernel : 2332058977720273330 % Nat.gcd 5804752896 1385067991648960512 ≠
        7422300082 % Nat.gcd 5804752896 1385067991648960512) eq
  · change Available (B t) (132668244065860900786+78794979080474198016*t)
    refine ⟨ThreeRow224Price.live_of_cheap
      (safe_at (f:=⟨132668244065860900786,78794979080474198016⟩) (by decide +kernel) t).1
      (Or.inr (by change (132668244065860900786+78794979080474198016*t)%288=82; omega)), by omega,?_,?_,?_,by unfold B; omega⟩
    · refine ⟨by omega,_,.breplace729_61,Row314IndependentOwnOne.replace729_61[25]'(by decide +kernel),
        List.getElem_mem (by decide +kernel),9152365231+5435817984*t,?_⟩
      change 132668244065860900786+78794979080474198016*t=15711262642+14495514624*(9152365231+5435817984*t)
      omega
    · intro u
      exact miss (w:=t) (t:=u) (by decide +kernel : 132668244065860900786 % Nat.gcd 362797056 78794979080474198016 ≠
        610846642 % Nat.gcd 362797056 78794979080474198016)
    · rintro ⟨u,eq⟩
      exact miss (w:=t) (t:=u) (by decide +kernel : 132668244065860900786 % Nat.gcd 5804752896 78794979080474198016 ≠
        7422300082 % Nat.gcd 5804752896 78794979080474198016) eq
  · change Available (B t) (149251774574093406130+88644351465533472768*t)
    refine ⟨ThreeRow224Price.live_of_cheap
      (safe_at (f:=⟨149251774574093406130,88644351465533472768⟩) (by decide +kernel) t).1
      (Or.inr (by change (149251774574093406130+88644351465533472768*t)%288=82; omega)), by omega,?_,?_,?_,by unfold B; omega⟩
    · refine ⟨by omega,_,.btickets81_37,Row314JointOwnOne.tickets81_37[0]'(by decide +kernel),
        List.getElem_mem (by decide +kernel),7907643560519+4696546738176*t,?_⟩
      change 149251774574093406130+88644351465533472768*t=27529138+18874368*(7907643560519+4696546738176*t)
      omega
    · intro u
      exact miss (w:=t) (t:=u) (by decide +kernel : 149251774574093406130 % Nat.gcd 362797056 88644351465533472768 ≠
        610846642 % Nat.gcd 362797056 88644351465533472768)
    · rintro ⟨u,eq⟩
      exact miss (w:=t) (t:=u) (by decide +kernel : 149251774574093406130 % Nat.gcd 5804752896 88644351465533472768 ≠
        7422300082 % Nat.gcd 5804752896 88644351465533472768) eq
  · change Available (B t) (298503549148191294898+177288702931066945536*t)
    refine ⟨ThreeRow224Price.live_of_cheap
      (safe_at (f:=⟨298503549148191294898,177288702931066945536⟩) (by decide +kernel) t).1
      (Or.inr (by change (298503549148191294898+177288702931066945536*t)%288=82; omega)), by omega,?_,?_,?_,by unfold B; omega⟩
    · refine ⟨by omega,_,.breplace729_70,Row314IndependentOwnOne.replace729_70[6]'(by decide +kernel),
        List.getElem_mem (by decide +kernel),1317940593419+782757789696*t,?_⟩
      change 298503549148191294898+177288702931066945536*t=248284594+226492416*(1317940593419+782757789696*t)
      omega
    · intro u
      exact miss (w:=t) (t:=u) (by decide +kernel : 298503549148191294898 % Nat.gcd 362797056 177288702931066945536 ≠
        610846642 % Nat.gcd 362797056 177288702931066945536)
    · rintro ⟨u,eq⟩
      exact miss (w:=t) (t:=u) (by decide +kernel : 298503549148191294898 % Nat.gcd 5804752896 177288702931066945536 ≠
        7422300082 % Nat.gcd 5804752896 177288702931066945536) eq
  · change Available (B t) (1194014196592763932594+709154811724267782144*t)
    refine ⟨ThreeRow224Price.live_of_cheap
      (safe_at (f:=⟨1194014196592763932594,709154811724267782144⟩) (by decide +kernel) t).1
      (Or.inr (by change (1194014196592763932594+709154811724267782144*t)%288=82; omega)), by omega,?_,?_,?_,by unfold B; omega⟩
    · refine ⟨by omega,_,.breplace243_130,Row314IndependentOwnOne.replace243_130[0]'(by decide +kernel),
        List.getElem_mem (by decide +kernel),494227722531+293534171136*t,?_⟩
      change 1194014196592763932594+709154811724267782144*t=3709800370+2415919104*(494227722531+293534171136*t)
      omega
    · intro u
      exact miss (w:=t) (t:=u) (by decide +kernel : 1194014196592763932594 % Nat.gcd 362797056 709154811724267782144 ≠
        610846642 % Nat.gcd 362797056 709154811724267782144)
    · rintro ⟨u,eq⟩
      exact miss (w:=t) (t:=u) (by decide +kernel : 1194014196592763932594 % Nat.gcd 5804752896 709154811724267782144 ≠
        7422300082 % Nat.gcd 5804752896 709154811724267782144) eq
  · change Available (B t) (1036470656764552114+615585774066204672*t)
    refine ⟨ThreeRow224Price.live_of_cheap
      (safe_at (f:=⟨1036470656764552114,615585774066204672⟩) (by decide +kernel) t).1
      (Or.inr (by change (1036470656764552114+615585774066204672*t)%288=82; omega)), by omega,?_,?_,?_,by unfold B; omega⟩
    · refine ⟨by omega,_,.breplace729_167,Row314IndependentOwnOne.replace729_167[13]'(by decide +kernel),
        List.getElem_mem (by decide +kernel),11917141+7077888*t,?_⟩
      change 1036470656764552114+615585774066204672*t=106913932210+86973087744*(11917141+7077888*t)
      omega
    · intro u
      exact miss (w:=t) (t:=u) (by decide +kernel : 1036470656764552114 % Nat.gcd 362797056 615585774066204672 ≠
        610846642 % Nat.gcd 362797056 615585774066204672)
    · rintro ⟨u,eq⟩
      exact miss (w:=t) (t:=u) (by decide +kernel : 1036470656764552114 % Nat.gcd 5804752896 615585774066204672 ≠
        7422300082 % Nat.gcd 5804752896 615585774066204672) eq

theorem bridge {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (buy : ∀ c, Available (B t) c → Q P c) : Q P (B t) :=
  replay inv checked t (fun g mem => buy _ (available t g mem))

#print axioms no_terminal
#print axioms no_interior
#print axioms only_caller
#print axioms caller
#print axioms no_six
#print axioms incoming
#print axioms available
#print axioms bridge
end CollatzConjecture.Row314Ray29Transfer
