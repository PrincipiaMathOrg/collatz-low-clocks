import Collatz.Community.Ledger.PureScaledPhaseBook

namespace CollatzConjecture.PureScaledPhaseBounds
open TriplingNineStackedThree
open PureScaledPhaseBook (Seed Good raw)
open private cell allGood labels phaseFound fromRaw from Collatz.Community.Ledger.PureScaledPhaseBook

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

abbrev laps (w : Seed) : ℕ :=
  if w.k=1 then 2 else if w.k=3 then 6 else if w.k=9 then 2 else 11

private theorem bounds : ∀ i : Fin 81,
    let w := cell i
    w.e≤21 ∧ w.o≤7 ∧ laps w≤11 ∧
      2^w.k≤3^w.o ∧ 2*(2^w.k)^(laps w)≤(3^w.o)^(laps w) := by decide +kernel

def periodBound (s : ℕ) : ℕ := 3^133*(2^s)^123

def ControlledPhase (s r : ℕ) : Prop :=
  ∃ D t₀ h : ℕ, 0<D ∧ D≤periodBound s ∧ t₀<D ∧ h≤16+11*s ∧
    81∣D ∧ t₀ ≡ r [MOD 81] ∧
    ∀ t, t ≡ t₀ [MOD D] → h≤t → PureVariableOddPayment.SmallReceipt (2^s) t

private theorem period_at (e o b s : ℕ) (eb : e≤21) (ob : o≤7) (bb : b≤11) :
    3^(e+o*(16+b*s))≤periodBound s := by
  have hb : o*b≤77 := Nat.mul_le_mul ob bb
  have hb' := Nat.mul_le_mul_right s hb
  have ho := Nat.mul_le_mul_right 16 ob
  have he : e+o*(16+b*s)≤133+77*s := by
    rw [show e+o*(16+b*s)=e+o*16+(o*b)*s by ring]
    omega
  calc
    _ ≤ (3:ℕ)^(133+77*s) := Nat.pow_le_pow_right (by decide) he
    _ = 3^133*(3^77)^s := by rw [pow_add,pow_mul]
    _ ≤ 3^133*(2^123)^s :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide +kernel) _)
    _ = periodBound s := by unfold periodBound; rw [←pow_mul,mul_comm 123 s,pow_mul]

private theorem margins (i : Fin 81) (s : ℕ) : ControlledPhase s (cell i).r := by
  let w := cell i
  let b := laps w
  let h := 16+b*s
  have ok := allGood i
  obtain ⟨eb,ob,bb,rate,amp⟩ := bounds i
  have low : 16≤h := by unfold h;omega
  have hh : h≤16+11*s := Nat.add_le_add_left (Nat.mul_le_mul_right _ bb) _
  have hi := period_at w.e w.o b s eb ob bb
  have eh : 4≤w.e := ok.2.2.2.2.1
  obtain ⟨t₀,bt,cl,all⟩ := phaseFound w h ok low
  refine ⟨3^(w.e+w.o*h),t₀,h,by positivity,hi,bt,hh,pow_dvd_pow 3 (by omega : 4≤w.e+w.o*h),cl,?_⟩
  intro t ht big
  obtain ⟨n,rawEq⟩ := all t ht big
  obtain ⟨C,Cpos,small,pay⟩ := fromRaw w h t n ok low rawEq
  have eq2 : (2:ℕ)^(w.k*h)=(2^w.k)^16*((2^w.k)^b)^s := by
    rw [show w.k*h=w.k*16+(w.k*b)*s by unfold h;ring,pow_add,pow_mul 2 w.k 16,
      pow_mul 2 (w.k*b) s,pow_mul 2 w.k b]
  have eq3 : (3:ℕ)^(w.o*h)=(3^w.o)^16*((3^w.o)^b)^s := by
    rw [show w.o*h=w.o*16+(w.o*b)*s by unfold h;ring,pow_add,pow_mul 3 w.o 16,
      pow_mul 3 (w.o*b) s,pow_mul 3 w.o b]
  have close : (2:ℕ)^s*2^(w.k*h)≤3^(w.o*h) := by
    rw [eq2,eq3]
    calc
      _ = (2^w.k)^16*(2*(2^w.k)^b)^s := by rw [mul_pow];ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left rate 16) (Nat.pow_le_pow_left amp s)
  have slope : (2:ℕ)^w.d≤3^w.e := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hd,_⟩ := ok
    exact hd
  have lift_bound : (2:ℕ)^s*2^(w.d+w.k*h)≤3^(w.e+w.o*h) := by
    rw [pow_add 2 w.d (w.k*h),pow_add 3 w.e (w.o*h),
      show (2:ℕ)^s*(2^w.d*2^(w.k*h))=2^w.d*(2^s*2^(w.k*h)) by ring]
    exact Nat.mul_le_mul slope close
  have lt := (Nat.mul_le_mul_right C lift_bound).trans_lt small
  rw [show (2:ℕ)^s*2^(w.d+w.k*h)*C=2^(w.d+w.k*h)*(2^s*C) by ring] at lt
  exact ⟨C,Cpos,Nat.lt_of_mul_lt_mul_left lt,pay⟩

theorem controlled (s r : ℕ) (hr : r<81) : ControlledPhase s r := by
  let i : Fin 81 := ⟨r,hr⟩
  have e : (cell i).r=r := labels i
  have proof := margins i s
  rw [e] at proof
  exact proof

private theorem next_in_class {D base : ℕ} (pos : 0<D) (hb : base<D) (N : ℕ) :
    ∃ t, N≤t ∧ t<N+D ∧ t ≡ base [MOD D] := by
  have hq := Nat.mod_add_div N D
  have hr := Nat.mod_lt N pos
  have hm (q : ℕ) : base+D*q ≡ base [MOD D] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right D q)).add_left base
  by_cases h : N≤base+D*(N/D)
  · exact ⟨base+D*(N/D),h,by omega,hm _⟩
  · refine ⟨base+D*(N/D+1),?_,?_,hm _⟩ <;> rw [Nat.mul_add,mul_one] <;> omega

private theorem dyadicCeil (M : ℕ) (pos : 0<M) : ∃ s : ℕ, M≤2^s ∧ 2^s≤2*M := by
  have hex : ∃ s : ℕ, M≤2^s := ⟨M,(Nat.lt_pow_self (by decide)).le⟩
  let s := Nat.find hex
  have hs : M≤2^s := Nat.find_spec hex
  refine ⟨s,hs,?_⟩
  by_cases z : s=0
  · rw [z,pow_zero]
    omega
  · obtain ⟨u,eq⟩ := Nat.exists_eq_succ_of_ne_zero z
    have low : (2:ℕ)^u<M := by
      by_contra no
      have hi := Nat.find_min' hex (show M≤2^u by omega)
      change s≤u at hi
      omega
    rw [eq,pow_succ]
    omega

theorem bounded (M r N : ℕ) (pos : 0<M) (hr : r<81) :
    ∃ t, N≤t ∧ t<N+2*(3^133*(2*M)^123) ∧ t ≡ r [MOD 81] ∧
      PureVariableOddPayment.SmallReceipt M t := by
  obtain ⟨s,Ms,sM⟩ := dyadicCeil M pos
  obtain ⟨D,t₀,h,dp,Dl,tb,hl,dvd,cl,all⟩ := controlled s r hr
  obtain ⟨t,tl,tu,mt⟩ := next_in_class dp tb (max N h)
  obtain ⟨C,cp,sm,pay⟩ := all t mt ((le_max_right N h).trans tl)
  have leBound : periodBound s≤3^133*(2*M)^123 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sM 123)
  have hs : 16+11*s≤periodBound s := by
    have p : s<(2:ℕ)^s := Nat.lt_pow_self (by decide)
    have rise : (2:ℕ)^s≤(2^s)^123 := by
      simpa using Nat.pow_le_pow_right (n:=(2:ℕ)^s) (by positivity) (by decide : 1≤123)
    calc
      _ ≤ 16*(s+1) := by omega
      _ ≤ 16*2^s := Nat.mul_le_mul_left _ p
      _ ≤ _ := Nat.mul_le_mul (by decide +kernel) rise
  have mx : max N h≤N+h := max_le (by omega) (by omega)
  have upper : t<N+2*(3^133*(2*M)^123) := by
    have le1 := hl.trans (hs.trans leBound)
    have le2 := Dl.trans leBound
    omega
  exact ⟨t,(le_max_left N h).trans tl,upper,(mt.of_dvd dvd).trans cl,
    C,cp,(Nat.mul_le_mul_right C Ms).trans_lt sm,pay⟩

#print axioms controlled
#print axioms bounded

def covered (b : ℕ) : Prop :=
  ∃ i : Fin 81, ∃ h t n : ℕ, 16≤h ∧ b=(2:ℕ)^(812+66*t)-12 ∧ raw (cell i) h t n

theorem pay {b : ℕ} {P : ℕ→Prop} (hit : covered b)
    (inv : ∀ j,P j ↔ P (shortcutStep j))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P b) :
    P b ↔ P (9*b-1) := by
  obtain ⟨i,h,t,n,h₁,rfl,cert⟩ := hit
  obtain ⟨_,_,_,bill⟩ := fromRaw (cell i) h t n (allGood i) h₁ cert
  exact (bill inv).2 below

theorem criterion {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔
    ((∀ k, ¬2^8 ∣ 56 + 72 * k → ¬HeightThreeResidualRank.covered k →
        ¬PureCurrentResidualRank.covered k → ¬PureGradeBookAffordability.BookRow (244 + 288 * k) →
        ¬PureVariableOddResidual.covered (244 + 288 * k) →
        ¬PureOddPhaseBook.covered (244 + 288 * k) →
        ¬covered (244 + 288 * k) →
        TriplingAgreementBelowWith ThreeHeightSixRank.W P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
    (∀ i, ¬2^6 ∣ 272 + 432 * i → i % 576 ≠ 76 →
        ¬ThreeHeightFourNineRank.Nine (91 + 144 * i) →
        TriplingAgreementBelowWith ThreeHeightSixRank.W P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
    (∀ h, ¬ (2^6 ∣ 46 + 162 * h ∨ 2^7 ∣ 56 + 216 * h ∨
        ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧
          (3 ^ (g + 8) * w) % 32 = 19) →
        TriplingAgreementBelowWith ThreeHeightSixRank.W P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  rw [PureOddPhaseBook.criterion inv]
  constructor
  · rintro ⟨row,rest⟩
    exact ⟨fun k a b c d e f _ below => row k a b c d e f below,rest⟩
  · rintro ⟨row,rest⟩
    refine ⟨?_,rest⟩
    intro k a b c d e f below
    by_cases hit : covered (244+288*k)
    · exact pay hit inv below
    · exact row k a b c d e f hit below


#print axioms criterion

end CollatzConjecture.PureScaledPhaseBounds
