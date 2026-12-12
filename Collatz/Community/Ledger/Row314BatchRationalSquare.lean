import Collatz.Community.Ledger.Row314BatchRationalSquareBudget
import Collatz.Community.Ledger.Row314RationalOrbitSquare
import Collatz.Community.Ledger.Row314RationalCyclePeriods

namespace CollatzConjecture.Row314BatchRationalSquare

open Row314BatchRationalReturns (Returns)
open Row314BatchRationalDiscount (cap)
open Row314BatchShieldCrossed (cost)
open Row314BatchRationalSquareBudget (coordinates point cheaper margins divisors)
open Row314RationalOrbitSquare (Contacts contacts_repeated)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)

set_option maxHeartbeats 2500000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2048

def Covered (W : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ c e f, Contacts x c e f ∧
    (0<c ∧ c%9=1 ∧ W c<W x) ∧ (0<e ∧ e%9=1 ∧ W e<W x) ∧ (0<f ∧ f%9=1 ∧ W f<W x)

theorem pay {x : ℕ} {W : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ v, P v ↔ P (shortcutStep v)) (covered : Covered W x)
    (below : Below W P x) : Q P x := by
  obtain ⟨c,e,f,sq,⟨cp,cu,cc⟩,⟨ep,eu,ec⟩,fp,fu,fc⟩ := covered
  exact sq.buy inv below cp cu cc ep eu ec fp fu fc

/-- The lower and upper rational anchors can enter different cycles with
    independent contraction rates. All three purchases are on the caller's ray. -/
theorem cylinder {a stride d j k p r o s : ℕ} {v : ℤ}
    (positive : 0<d) (primeToSix : Nat.Coprime d 6)
    (lower : Returns d ((d:ℤ)*a+(stride:ℤ)*v) j p o)
    (upper : Returns d (9*((d:ℤ)*a+(stride:ℤ)*v)-d) k r s)
    (gainL : (3:ℕ)^o<2^p) (gainU : (3:ℕ)^s<2^r)
    (apos : 0<a) (step : 0<stride) (ray : ∀ b, (a+stride*b)%576=82) :
    ∃ M u : ℕ, ∀ z : ℕ, ∀ extra : ℕ → Prop,
      Covered (cost extra) (a+stride*(u+2^M*z)) := by
  obtain ⟨n,_,lowerFee,lowerDiv⟩ := Row314RationalCyclePeriods.period positive primeToSix gainL
  obtain ⟨m,_,upperFee,upperDiv⟩ := Row314RationalCyclePeriods.period positive primeToSix gainU
  let H := max j k
  let M := H+p*n+r*m
  let head : ℕ := 2^M
  let L : ℕ := 2^(H+r*m)*3^(o*n)
  let U : ℕ := 2^(H+p*n)*3^(s*m)
  let B : ℕ := 2^H*3^(o*n+s*m)
  have oddN := Nat.coprime_two_right.mp (primeToSix.coprime_dvd_right (by decide : 2 ∣ 6))
  have odd : (d:ℤ)%2=1 := by obtain ⟨b,hb⟩ := oddN; omega
  obtain ⟨w,u,coordinate⟩ := coordinates (d:=(d:ℤ)) (by exact_mod_cast positive) odd v M
  obtain ⟨dl,du,db⟩ := divisors (H:=H) lowerDiv upperDiv
  obtain ⟨fl,fu,fb⟩ := margins (H:=H) lowerFee upperFee
  let N := cap*(a+stride*u L)+cap*(a+stride*u U)+cap*(a+stride*u B)+1
  refine ⟨M,u head+head*N,?_⟩
  intro z extra
  let t := N+z
  let X := fun b : ℕ => a+stride*(u b+b*t)
  have orig : a+stride*(u head+head*N+2^M*z) = X head := by dsimp only [X,t,head]; ring
  rw [orig]
  have rep (b : ℕ) (pos : 0<b) (div : (d:ℤ)∣(2:ℤ)^M-(b:ℤ)) :=
    point (a:=a) (s:=stride) (coordinate b pos div) t
  have positiveX (b : ℕ) : 0<X b := Nat.add_pos_left apos _
  have unitX (b : ℕ) : X b%9=1 := by have q : X b%576=82 := ray _; omega
  have meet : Contacts (X head) (X L) (X U) (X B) := by
    apply contacts_repeated (w:=(stride:ℤ)*(w+(d:ℤ)*(t:ℤ))) odd lower upper n m
      (le_max_left j k) (le_max_right j k) (positiveX _) (positiveX _) (positiveX _) (positiveX _)
    · simpa only [head,M,Nat.cast_pow,Nat.cast_ofNat] using
        rep head (Nat.two_pow_pos M) (by simp [head])
    · simpa only [L,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using rep L (by dsimp [L]; positivity) dl
    · simpa only [U,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using rep U (by dsimp [U]; positivity) du
    · simpa only [B,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using rep B (by dsimp [B]; positivity) db
  refine ⟨_,_,_,meet,⟨positiveX _,unitX _,?_⟩,⟨positiveX _,unitX _,?_⟩,positiveX _,unitX _,?_⟩
  · exact cheaper ray step fl (show cap*(a+stride*u L)<t by dsimp only [t,N]; omega) extra
  · exact cheaper ray step fu (show cap*(a+stride*u U)<t by dsimp only [t,N]; omega) extra
  · exact cheaper ray step fb (show cap*(a+stride*u B)<t by dsimp only [t,N]; omega) extra

/-- At denominator five the return rates are 3/8 and 27/32. -/
theorem phase5 : ∃ M u : ℕ, ∀ z : ℕ, ∀ extra : ℕ → Prop,
    Covered (cost extra) (82+576*(u+2^M*z)) :=
  cylinder (d:=5) (v:=8) (j:=39) (k:=53) (p:=3) (r:=5) (o:=1) (s:=3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (fun b => by omega)

#print axioms pay
#print axioms cylinder
#print axioms phase5
end CollatzConjecture.Row314BatchRationalSquare
