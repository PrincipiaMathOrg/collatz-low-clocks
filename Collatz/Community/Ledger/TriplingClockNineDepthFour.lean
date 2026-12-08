import Collatz.Community.Ledger.TriplingClockNinePairReduction
import Collatz.Community.Ledger.TriplingClockTenHalfParent

/-! The depth-four, exponent-seven profile at clock nine. Both relays are
priced at the physical parent, including the exceptional ternary progression. -/

namespace CollatzConjecture.TriplingClockNineDepthFour
open TriplingAffineRoute TriplingAffinePairRoute TriplingAffinePriceBank
open private paired_row Certified from Collatz.Community.Ledger.TriplingClockNinePairReduction
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private large from Collatz.Community.Ledger.TriplingAffineTwelveReduction
open private masked_budget from Collatz.Community.Ledger.TriplingAffineElevenReduction
open private even_price from Collatz.Community.Ledger.TriplingClockTenHalfParent
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem coordinate {u v : ℕ} (odd : Odd v) (adm : (16*u)%9=1)
    (shape : 2187*u=1+512*v) : ∃ k, u=4387+9216*k ∧ v=18739+39366*k := by
  obtain ⟨j,hj⟩:=odd
  have b : 2187*u ≡ 2187*4387 [MOD 1024] := by
    change (2187*u)%1024=513
    rw [shape,hj,show (1+512*(2*j+1))=513+1024*j by ring,Nat.add_mul_mod_self_left]
  have t : 16*u ≡ 16*4387 [MOD 9] := adm
  have res := (Nat.modEq_and_modEq_iff_modEq_mul (show Nat.Coprime 9 1024 by decide)).mp
    ⟨t.cancel_left_of_coprime (by decide),b.cancel_left_of_coprime (by decide)⟩
  change u%9216=4387 at res
  let k:=u/9216
  have uk : u=4387+9216*k := by
    change u=4387+9216*(u/9216)
    rw [←res,Nat.mod_add_div]
  refine ⟨k,uk,?_⟩
  clear * -shape uk
  omega

private theorem pole_index {k : ℕ} (h : (14806+31104*k)%4782969=4782952) :
    k%19683=14608 := by
  let q:=(14806+31104*k)/4782969
  have eq : 61+128*k=19683*(q+1) := by dsimp [q]; omega
  have hres : 128*k ≡ 128*14608 [MOD 19683] := by
    have orig : 128*k=19622+19683*q := by clear * -eq;omega
    change (128*k)%19683=19622
    rw [orig,Nat.add_mul_mod_self_left]
  exact hres.cancel_left_of_coprime (by decide)

private def poleRoute : Route := .interval [] (decode "DIDIDIIDDDIIDIDIDDIIRHHOHHH")
/-- The finite certificates consist of the physical paired-row routes and one
interval route for the charged ternary progression at depth four. -/
def Checks (r : Rule) : Prop := Certified r ∧ accepts r poleRoute
    (2154107440,2902376448) (1,0) (575077267,774840978)=true
instance (r : Rule) : Decidable (Checks r) := by unfold Checks; infer_instance
private theorem checked : Checks TriplingClockTenPolePriceBank.rule := by decide +kernel

/-- The upper label of every physical depth-four, exponent-seven parent is funded. -/
theorem paid_via {P : ℕ → Prop} {base V : ℕ → ℕ} {r : Rule}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    (price : Prices r V) (cert : Checks r)
    (evenPrice : ∀ n,n%4=2 → V n≤TriplingClockElevenPriceBank.rank base n)
    {u v : ℕ} (odd : Odd v) (adm : (16*u)%9=1) (shape : 2187*u=1+512*v)
    (raw : 16*u≤V (16*u))
    (pay : ∀ n,0<n → 38*n<V (16*u) → (P n ↔ P 1))
    (below : TriplingAgreementBelowWith V P (16*u)) : P v ↔ P 1 := by
  obtain ⟨k,uk,vk⟩:=coordinate odd adm shape
  by_cases pole : (14806+31104*k)%4782969=4782952
  · have res:=pole_index pole
    let t:=k/19683
    have kt : k=14608+19683*t := by dsimp [t];omega
    have bu : value (2154107440,2902376448) t=16*u := by dsimp only [value];clear * -uk kt;omega
    have vu : value (575077267,774840978) t=v := by dsimp only [value];clear * -vk kt;omega
    have lab:=sound hp price below pay poleRoute (2154107440,2902376448) (1,0)
      (575077267,774840978) t (bu ▸ raw) cert.2
    rw [vu] at lab
    simpa only [value,Nat.zero_mul,Nat.add_zero] using lab.symm
  let g:=14806+31104*k
  let c:=1234+2592*k
  have buy (n : ℕ) (two : n%4=2) (nz : n%64≠0) (bin : n%1099511627776≠1099511627768)
      (plus : n%4782969≠1) (minus : n%4782969≠4782952) (pos : 0<n) (ad : n%9=1)
      (cost : n<16*u) : P n ↔ P (9*n-1) := by
    apply below n pos ad
    exact ((evenPrice n two).trans (even_price hb (by omega) nz bin plus minus)).trans_lt (cost.trans_le raw)
  have cg := buy c (by dsimp [c];omega) (by dsimp [c];omega) (by dsimp [c];omega)
    (by dsimp [c];omega) (by dsimp [c];omega) (by dsimp [c];omega)
    (by dsimp [c];omega) (by dsimp [c];clear * -uk;omega)
  have gg := buy g (by dsimp [g];omega) (by dsimp [g];omega) (by dsimp [g];omega)
    (by dsimp [g];omega) pole (by dsimp [g];omega)
    (by dsimp [g];omega) (by dsimp [g];clear * -uk;omega)
  have pc:=pay c (by dsimp [c];omega)
    ((show 38*c<16*u by dsimp [c];clear * -uk;omega).trans_le raw)
  have a:=link hp (133253,279936) (18739,39366) 6 0 (by decide) k
  have b:=link hp (14806,31104) (11105,23328) 3 1 (by decide) k
  dsimp only [value] at a b
  have gq : 9*g-1=133253+279936*k := by dsimp [g];omega
  have cq : 9*c-1=11105+23328*k := by dsimp [c];omega
  rw [gq] at gg
  rw [cq] at cg
  exact vk ▸ a.symm.trans (gg.symm.trans (b.trans (cg.symm.trans pc)))


private theorem two_price {base : ℕ → ℕ} (n : ℕ) (two : n%4=2) :
    TriplingClockTenPolePriceBank.rank base n≤TriplingClockElevenPriceBank.rank base n :=
  (TriplingClockTenPolePriceBank.rank_eq_of_even base (Nat.even_iff.mpr (by omega))).le

/-- The funded cofactor at the original pole-price rank. -/
theorem paid {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {u v : ℕ} (odd : Odd v) (adm : (16*u)%9=1) (shape : 2187*u=1+512*v)
    (below : TriplingAgreementBelowWith (TriplingClockTenPolePriceBank.rank base) P (16*u)) :
    P v ↔ P 1 :=
  paid_via hp hb (TriplingClockTenPolePriceBank.prices hb) checked two_price odd adm shape
    ((extendedTriplingWeight_ge _).trans ((hb.1 _).trans (TriplingClockTenPolePriceBank.bounds hb _).1))
    (fun _ p h => TriplingClockTenPolePriceBank.initial_interval hp (TriplingClockTenPolePriceBank.prices hb) below p h) below
private theorem seven_paid {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n))
    {u v : ℕ} (shape : 2187*u=1+512*v)
    (raw : 16*u≤V (16*u))
    (pay : ∀ n,0<n → 38*n<V (16*u) → (P n ↔ P 1)) :
    P u ↔ P 1 := by
  have md : 2187*u ≡ 2187*291 [MOD 512] := by
    rw [shape]
    change (1+512*v)%512=1
    omega
  have ur : u%512=291 := md.cancel_left_of_coprime (by decide)
  let k:=u/512
  have uk : u=291+512*k := by dsimp [k];rw [←ur,Nat.mod_add_div]
  have hit:=shortcutIterate_add_pow 9 291 k
  rw [show (2:ℕ)^9=512 by decide,show shortcutStep^[9] 291=47 by decide,
    show shortcutSlope 9 291=81 by decide,←uk] at hit
  exact (labels hp hit).trans (pay _ (by omega)
    ((show 38*(47+81*k)<16*u by clear * -uk;omega).trans_le raw))

/-- A price-rule-parametric reduction to two physical comparison forms. -/
theorem clock_nine_via {P : ℕ → Prop} {base V : ℕ → ℕ} {r : Rule}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    (price : Prices r V) (cert : Checks r)
    (evenPrice : ∀ n,n%4=2 → V n≤TriplingClockElevenPriceBank.rank base n)
    (interval : ∀ {b n},TriplingAgreementBelowWith V P b → 0<n → 38*n<V b → (P n ↔ P 1))
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+512*v)
    (raw : 2^d*u≤V (2^d*u)) (heavy : mask (2^d*u) → 152*(2^d*u)≤V (2^d*u))
    (below : TriplingAgreementBelowWith V P (2^d*u)) :
    (P (2^d*u) ↔ P (9*(2^d*u)-1)) ↔
      ((D=3 → (P (3*v) ↔ P v)) ∧ ((D=4 ∨ D=5) → (P (v+1) ↔ P v))) := by
  have pos : 0<u := by by_contra! no;simp [Nat.eq_zero_of_le_zero no] at shape;omega
  have lower := labels hp (shortcutFork_halvings d u)
  have upper := triplingUpperHalving_upperLabel hp (h:=d) (d:=D) (g:=9) pos (by decide) phase shape
  have pair := iff_congr lower upper
  have t3 (d3 : D=3) : P u ↔ P (3*v) := by
    have e := TriplingOddZeroFold.odd_merger (b:=u) (v:=v) 1 odd
      (by change 27*u=1+512*v; simpa only [d3,show (3:ℕ)^3=27 by decide] using shape)
    simpa only [pow_one] using (labels hp e).trans (hp _).symm
  have t45 (r : D=4 ∨ D=5) : P u ↔ P (v+1) := by
    simpa only [Nat.add_comm 1 v] using labels hp (TriplingClockTenTwoForms.prefix_nine r shape)
  have t7 (d4 : d=4) (d7 : D=7) : P u ↔ P 1 := by
    subst d;subst D
    exact seven_paid hp shape raw (fun _ => interval below)
  constructor
  · intro agr
    have uv := pair.mp agr
    exact ⟨fun h => (t3 h).symm.trans uv,fun h => (t45 h).symm.trans uv⟩
  rintro ⟨three,four⟩
  by_cases mark : mask (2^d*u)
  · exact large hp interval (by positivity) (heavy mark) below
  apply pair.mpr
  by_cases is3 : D=3
  · exact (t3 is3).trans (three is3)
  by_cases is45 : D=4 ∨ D=5
  · exact (t45 is45).trans (four is45)
  by_cases special : d=4 ∧ D=7
  · obtain ⟨rfl,rfl⟩:=special
    exact (t7 rfl rfl).trans (paid_via hp hb price cert evenPrice odd adm shape raw (fun _ => interval below) below).symm
  have dmax : d≤7 := by
    by_contra! big
    exact mark (Or.inl (Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 big).trans (dvd_mul_right _ _))))
  have high : 6≤D := by
    by_contra! low
    obtain ⟨rfl,rfl⟩ : d=0 ∧ D=2 := by clear * -phase is3 is45 low;omega
    change 9*u=1+512*v at shape
    exact mark (Or.inr (Or.inr (show (2^0*u)%4=1 by simp only [pow_zero,one_mul];clear * -shape;omega)))
  exact paired_row hp price cert.1 (by omega) dmax odd high (by omega) phase adm shape raw
    (fun _ => interval below) below

/-- At clock nine only the physical exponent-three tripling comparison
and the physical exponent-four/five adjacent comparison remain. -/
theorem clock_nine_iff {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+512*v)
    (below : TriplingAgreementBelowWith (TriplingClockTenPolePriceBank.rank base) P (2^d*u)) :
    (P (2^d*u) ↔ P (9*(2^d*u)-1)) ↔
      ((D=3 → (P (3*v) ↔ P v)) ∧ ((D=4 ∨ D=5) → (P (v+1) ↔ P v))) :=
  clock_nine_via hp hb (TriplingClockTenPolePriceBank.prices hb) checked two_price
    (TriplingClockTenPolePriceBank.initial_interval hp (TriplingClockTenPolePriceBank.prices hb))
    odd adm phase shape
    ((extendedTriplingWeight_ge _).trans ((hb.1 _).trans (TriplingClockTenPolePriceBank.bounds hb _).1))
    (fun h => (masked_budget base _ h).trans (TriplingClockTenPolePriceBank.extends_rank base _)) below

#print axioms paid_via
#print axioms clock_nine_via
#print axioms paid
#print axioms clock_nine_iff
end CollatzConjecture.TriplingClockNineDepthFour
