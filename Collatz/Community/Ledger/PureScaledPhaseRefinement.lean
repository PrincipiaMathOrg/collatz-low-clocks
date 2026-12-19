import Collatz.Community.Ledger.PureScaledPhaseBounds

namespace CollatzConjecture.PureScaledPhaseRefinement
open PureScaledPhaseBook (Seed Good raw H Q)
open PureScaledPhaseBounds (laps periodBound)
open private period_at dyadicCeil next_in_class from Collatz.Community.Ledger.PureScaledPhaseBounds
open private phaseFound fromRaw from Collatz.Community.Ledger.PureScaledPhaseBook

def Centre (m : ℕ) (w : Seed) : Prop :=
  (w.u*Nat.powMod 2 (812+w.d+66*w.r) (3^(m+2)))%(3^(m+2)) =
    (w.J*2^w.s)%(3^(m+2))

instance (m : ℕ) (w : Seed) : Decidable (Centre m w) := by
  unfold Centre
  infer_instance

theorem gradeOfRaw (m : ℕ) {w : Seed} {h t n : ℕ}
    (ok : Good w) (centre : Centre m w) (height : m+2≤w.o*h)
    (cert : raw w h t n) : t ≡ w.r [MOD 3^m] := by
  have sd := ok.2.2.1
  have cp : w.u.Coprime 3 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cp,_⟩ := ok
    exact cp
  have slope : w.u*2^(812+w.d+66*t)*2^(w.k*h) =
      w.J*2^w.s*2^(w.k*h)+(H w*(1+9*n)+w.L)*3^(w.v+w.o*h) := by
    change Q w*2^(812+66*t)*2^(w.s+w.k*h)=
      w.J*2^(w.s+w.k*h)+(H w*(1+9*n)+w.L)*3^(w.v+w.o*h) at cert
    rw [pow_add 2 w.s (w.k*h), ←mul_assoc] at cert
    have e : (2:ℕ)^(812+w.d+66*t)=2^(w.d-w.s)*2^(812+66*t)*2^w.s := by
      rw [←pow_add, ←pow_add]
      congr 1
      omega
    have eq : Q w*2^(812+66*t)*2^w.s=w.u*2^(812+w.d+66*t) := by
      rw [e]
      unfold Q
      ring
    rw [eq] at cert
    rw [←mul_assoc] at cert
    exact cert
  have zero : (H w*(1+9*n)+w.L)*3^(w.v+w.o*h) ≡ 0 [MOD 3^(m+2)] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega)) _)
  have close : (w.u*2^(812+w.d+66*t))*2^(w.k*h) ≡
      (w.J*2^w.s)*2^(w.k*h) [MOD 3^(m+2)] := by
    rw [slope]
    simpa using zero.add_left (w.J*2^w.s*2^(w.k*h))
  rw [mul_comm (w.u*2^(812+w.d+66*t)),mul_comm (w.J*2^w.s)] at close
  have key : w.u*2^(812+w.d+66*t) ≡ w.J*2^w.s [MOD 3^(m+2)] :=
    Nat.ModEq.cancel_left_of_coprime (((by decide : Nat.Coprime 3 2).pow_left (m+2)).pow_right (w.k*h)) close
  have cent : w.u*2^(812+w.d+66*w.r) ≡ w.J*2^w.s [MOD 3^(m+2)] := by
    unfold Centre at centre
    rw [Nat.powMod_def, Nat.mul_mod_mod] at centre
    exact centre
  exact PureVariableOddCoarse.gradeMod m (812+w.d) t w.r
    (Nat.ModEq.cancel_left_of_coprime (cp.symm.pow_left (m+2)) (key.trans cent.symm))

theorem phase (m : ℕ) (w : Seed) (h : ℕ) (ok : Good w)
    (centre : Centre m w) (me : m≤w.e) (hm : m+2≤w.o*h) (hl : 16≤h) :
    ∃ t₀<3^(w.e+w.o*h), t₀ ≡ w.r [MOD 3^m] ∧
      ∀ t, t ≡ t₀ [MOD 3^(w.e+w.o*h)] → h≤t → ∃ n, raw w h t n := by
  obtain ⟨t₀,tb,_,all⟩ := phaseFound w h ok hl
  let D := (3:ℕ)^(w.e+w.o*h)
  have bound : h≤t₀+D*h := Nat.le_add_left _ _ |>.trans' (by
    have dp : 1≤D := Nat.succ_le_of_lt (by unfold D; positivity)
    simpa using Nat.mul_le_mul_right h dp)
  have md : t₀+D*h ≡ t₀ [MOD D] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right D h)).add_left t₀
  obtain ⟨n,cert⟩ := all _ md bound
  have gt := gradeOfRaw m ok centre hm cert
  exact ⟨t₀,tb,((md.of_dvd (pow_dvd_pow 3 (me.trans (Nat.le_add_right _ _)))).symm.trans gt),all⟩

def Bounds (w : Seed) : Prop :=
  w.e≤21 ∧ w.o≤7 ∧ laps w≤11 ∧
    2^w.k≤3^w.o ∧ 2*(2^w.k)^(laps w)≤(3^w.o)^(laps w)

instance (w : Seed) : Decidable (Bounds w) := by
  unfold Bounds
  infer_instance

def Controlled (s m r : ℕ) : Prop :=
  ∃ D t₀ h : ℕ, 0<D ∧ D≤periodBound s ∧ t₀<D ∧ h≤16+11*s ∧
    3^m∣D ∧ t₀ ≡ r [MOD 3^m] ∧
    ∀ t, t ≡ t₀ [MOD D] → h≤t → PureVariableOddPayment.SmallReceipt (2^s) t

theorem controlled (s m : ℕ) (w : Seed) (ok : Good w)
    (bd : Bounds w) (centre : Centre m w) (me : m≤w.e) (hmax : m+2≤16) :
    Controlled s m w.r := by
  let b := laps w
  let h := 16+b*s
  obtain ⟨eb,ob,bb,rate,amp⟩ := bd
  have low : 16≤h := by unfold h;omega
  have hh : h≤16+11*s := Nat.add_le_add_left (Nat.mul_le_mul_right _ bb) _
  have hi := period_at w.e w.o b s eb ob bb
  have height : m+2≤w.o*h :=
    (hmax.trans low).trans (by simpa using Nat.mul_le_mul_right h (Nat.succ_le_of_lt ok.2.1))
  obtain ⟨t₀,bt,cl,all⟩ := phase m w h ok centre me height low
  refine ⟨3^(w.e+w.o*h),t₀,h,by positivity,hi,bt,hh,pow_dvd_pow 3 (me.trans (Nat.le_add_right _ _)),cl,?_⟩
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

theorem bounded (M m r N : ℕ) (pos : 0<M) (every : ∀ s, Controlled s m r) :
    ∃ t, N≤t ∧ t<N+2*(3^133*(2*M)^123) ∧ t ≡ r [MOD 3^m] ∧
      PureVariableOddPayment.SmallReceipt M t := by
  obtain ⟨s,Ms,sM⟩ := dyadicCeil M pos
  obtain ⟨D,t₀,h,dp,Dl,tb,hl,dvd,cl,all⟩ := every s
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

#print axioms phase
#print axioms controlled
#print axioms bounded
end CollatzConjecture.PureScaledPhaseRefinement
