import Collatz.Community.Ledger.PureScaledPhaseRefinement

namespace CollatzConjecture.PureScaledPhaseDeepBound
open PureScaledPhaseBook (Seed Good)
open PureScaledPhaseRefinement (Centre phase)
open private fromRaw from Collatz.Community.Ledger.PureScaledPhaseBook
open private dyadicCeil next_in_class from Collatz.Community.Ledger.PureScaledPhaseBounds

abbrev blockCount (w : Seed) : ℕ :=
  if w.k=14 then 4 else PureScaledPhaseBounds.laps w

def Bounds (w : Seed) : Prop :=
  blockCount w≤11 ∧ w.e+16*w.o≤164 ∧ w.o*blockCount w≤77 ∧
    w.e+16*w.o+w.o*blockCount w≤240 ∧ 2^w.k≤3^w.o ∧
    2*(2^w.k)^(blockCount w)≤(3^w.o)^(blockCount w)

instance (w : Seed) : Decidable (Bounds w) := by
  unfold Bounds
  infer_instance

def periodBound (s : ℕ) : ℕ :=
  if s=0 then 3^164 else 3^163*(2^s)^123

private theorem period_at (w : Seed) (s : ℕ) (ok : Bounds w) :
    3^(w.e+w.o*(16+blockCount w*s))≤periodBound s := by
  obtain ⟨_,init,rate,first,_,_⟩ := ok
  by_cases z : s=0
  · subst s
    simp only [mul_zero, add_zero, periodBound]
    rw [mul_comm w.o 16]
    exact Nat.pow_le_pow_right (by decide) init
  · obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero z
    have rat := Nat.mul_le_mul_right j rate
    have ex : w.e+w.o*(16+blockCount w*s)≤163+77*s := by
      rw [eq, show w.e+w.o*(16+blockCount w*(j+1))=
        w.e+16*w.o+w.o*blockCount w+(w.o*blockCount w)*j by ring]
      omega
    simp only [periodBound,ite_eq_right z]
    calc
      _ ≤ (3:ℕ)^(163+77*s) := Nat.pow_le_pow_right (by decide) ex
      _ = 3^163*(3^77)^s := by rw [pow_add,pow_mul]
      _ ≤ 3^163*(2^123)^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide +kernel) _)
      _ = _ := by rw [←pow_mul,mul_comm 123 s,pow_mul]

def Controlled (s m r : ℕ) : Prop :=
  ∃ D t₀ h : ℕ, 0<D ∧ D≤periodBound s ∧ t₀<D ∧ h≤16+11*s ∧
    3^m∣D ∧ t₀ ≡ r [MOD 3^m] ∧
    ∀ t, t ≡ t₀ [MOD D] → h≤t → PureVariableOddPayment.SmallReceipt (2^s) t

theorem controlled (s m : ℕ) (w : Seed) (ok : Good w)
    (bd : Bounds w) (centre : Centre m w) (me : m≤w.e) (hmax : m+2≤16) :
    Controlled s m w.r := by
  let b := blockCount w
  let h := 16+b*s
  have hi := period_at w s bd
  obtain ⟨bb,_,_,_,rate,amp⟩ := bd
  have low : 16≤h := by unfold h;omega
  have hh : h≤16+11*s := Nat.add_le_add_left (Nat.mul_le_mul_right _ bb) _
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
    ∃ t, N≤t ∧ t<N+2*(3^163*(2*M)^123) ∧ t ≡ r [MOD 3^m] ∧
      PureVariableOddPayment.SmallReceipt M t := by
  obtain ⟨s,Ms,sM⟩ := dyadicCeil M pos
  obtain ⟨D,t₀,h,dp,Dl,tb,hl,dvd,cl,all⟩ := every s
  obtain ⟨t,tl,tu,mt⟩ := next_in_class dp tb (max N h)
  obtain ⟨C,cp,sm,pay⟩ := all t mt ((le_max_right N h).trans tl)
  have leBound : periodBound s≤3^163*(2*M)^123 := by
    by_cases z : s=0
    · have ht : (2:ℕ)≤2*M := by omega
      rw [periodBound,ite_eq_left z]
      exact (by decide +kernel : (3:ℕ)^164≤3^163*2^123).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 123))
    · rw [periodBound,ite_eq_right z]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sM 123)
  have hs : 16+11*s≤3^163*(2*M)^123 := by
    have p : s<(2:ℕ)^s := Nat.lt_pow_self (by decide)
    have rise : (2:ℕ)^s≤(2^s)^123 := by
      simpa using Nat.pow_le_pow_right (n:=(2:ℕ)^s) (by positivity) (by decide : 1≤123)
    calc
      _ ≤ 16*(s+1) := by omega
      _ ≤ 16*2^s := Nat.mul_le_mul_left _ p
      _ ≤ 3^163*(2^s)^123 := Nat.mul_le_mul (by decide +kernel) rise
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sM 123)
  have mx : max N h≤N+h := max_le (by omega) (by omega)
  have upper : t<N+2*(3^163*(2*M)^123) := by
    have le1 := hl.trans hs
    have le2 := Dl.trans leBound
    omega
  exact ⟨t,(le_max_left N h).trans tl,upper,(mt.of_dvd dvd).trans cl,
    C,cp,(Nat.mul_le_mul_right C Ms).trans_lt sm,pay⟩

#print axioms controlled
#print axioms bounded
end CollatzConjecture.PureScaledPhaseDeepBound
