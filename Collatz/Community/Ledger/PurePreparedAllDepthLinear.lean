import Collatz.Community.Ledger.PreparedAffineLinear
import Collatz.Community.Ledger.PurePreparedAllDepth
import Collatz.Community.Ledger.PurePreparedLowerAnyClock
import Collatz.Community.Ledger.PureDirectDyadicRefinement

namespace CollatzConjecture.PurePreparedAllDepthLinear
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open PureUpperMersenneEntry (b)
open UniversalIntegerRelay (C)
open PurePreparedAllDepth (Ready)
open private select_phase add_multiple_mod from Collatz.Community.Ledger.PureDirectDyadicRefinement
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

abbrev W := EvenCoverActualParent.W

private theorem dyadic_div (m M : ℕ) (h : m≤M) : (2:ℕ)^m∣2^M := by
  refine ⟨2^(M-m),?_⟩
  rw [←pow_add,show m+(M-m)=M by omega]

private theorem lower_progression (m r n : ℕ) (hn : 4≤n) (room : n≤a r) :
    ∃ H s : ℕ, H≤14*(m+3)+11*(n-4)+(m+3+(n-4))/2+32 ∧ s<2^H ∧ ∀ v : ℕ,
      let t := r+2^m*s+2^(m+H)*v
      shortcutStep^[m+3+H] (3^(a t-4)-1)=shortcutStep^[m+3+H] (3^(a t-n)-1) := by
  obtain ⟨H,s,hcost,hs,hall⟩ := PreparedAffineLinear.prepared_progression_linear
    (3^66) ((3^66-1)/8) (a r-4) (a r-n) 1 1 m (n-4)
    (by decide +kernel) (by decide +kernel)
    (by
      have h : 0<(3:ℕ)^(a r-4) := by positivity
      omega)
    (by
      have h : 0<(3:ℕ)^(a r-n) := by positivity
      omega) (by decide) (by decide) (by unfold a at *;omega) (by omega)
  refine ⟨H,s,hcost,hs,?_⟩
  intro v
  let w := s+2^H*v
  let t := r+2^m*s+2^(m+H)*v
  have ht : t=r+2^m*w := by dsimp [t,w];rw [pow_add];ring
  have e1 : a t-4=a r-4+66*(2^m*w) := by rw [ht];unfold a;omega
  have e2 : a t-n=a r-n+66*(2^m*w) := by rw [ht];unfold a at *;omega
  change shortcutStep^[m+3+H] (3^(a t-4)-1)=shortcutStep^[m+3+H] (3^(a t-n)-1)
  simp only [e1,e2,pow_add,pow_mul]
  simpa only [pow_mul] using hall v

private theorem upper_progression (m r : ℕ) :
    ∃ H s : ℕ, H≤14*(m+3)+(m+3)/2+32 ∧ s<2^H ∧ ∀ v : ℕ,
      let t := r+2^m*s+2^(m+H)*v
      shortcutStep^[m+3+H] (3^(b t)-17)=shortcutStep^[m+3+H] (3^(b t)-1) := by
  have hd : 17≤(3:ℕ)^(b r) := by
    have h := Nat.pow_le_pow_right (by decide : 1≤(3:ℕ)) (show 3≤b r by unfold b;omega)
    omega
  obtain ⟨H,s,hcost,hs,hall⟩ := PreparedAffineLinear.prepared_progression_linear
    (3^42) ((3^42-1)/8) (b r) (b r) 17 1 m 0
    (by decide +kernel) (by decide +kernel) hd (by
      have h : 0<(3:ℕ)^(b r) := by positivity
      omega) (by decide) (by decide) (by omega) (by omega)
  refine ⟨H,s,by omega,hs,?_⟩
  intro v
  let w := s+2^H*v
  let t := r+2^m*s+2^(m+H)*v
  have ht : t=r+2^m*w := by dsimp [t,w];rw [pow_add];ring
  have e : b t=b r+42*(2^m*w) := by rw [ht];unfold b;omega
  change shortcutStep^[m+3+H] (3^(b t)-17)=shortcutStep^[m+3+H] (3^(b t)-1)
  rw [e,pow_add,pow_mul]
  exact hall v

/-- Construct the upper merger first, then the lower merger inside
the upper merger's entire dyadic cylinder. Pad the upper clock to the
final depth without changing its physical wallet order. -/
theorem nested_contacts_linear (m r n : ℕ) (hn : 4≤n) (room : n≤a r) :
    ∃ M R HL HU : ℕ, m≤M ∧ 4*M≤961*m+46*(n-4)+4983 ∧
      r≤R ∧ R<r+2^M ∧ R%2^m=r%2^m ∧
      HL≤M+3 ∧ HU=M+3 ∧
      ∀ v : ℕ, let t := R+2^M*v
      shortcutStep^[HL] (3^(a t-4)-1)=shortcutStep^[HL] (3^(a t-n)-1) ∧
      shortcutStep^[HU] (3^(b t)-17)=shortcutStep^[HU] (3^(b t)-1) := by
  obtain ⟨U,u,hcostU,hu,hup⟩ := upper_progression m r
  let rU := r+2^m*u
  let mU := m+U
  have room' : n≤a rU := by unfold a at *;dsimp [rU];omega
  obtain ⟨L,s,hcostL,hs,hl⟩ := lower_progression mU rU n hn room'
  let R := rU+2^mU*s
  let M := mU+L
  have hm : m≤M := by dsimp [M,mU];omega
  have hr : r≤R := by dsimp [R,rU];omega
  have boundU : 2*mU≤31*m+151 := by dsimp [mU];omega
  have boundL : 2*M≤31*mU+23*(n-4)+151 := by dsimp [M];omega
  have bound : 4*M≤961*m+46*(n-4)+4983 := by omega
  have hu' : 2^m*u<2^mU := by
    dsimp [mU]
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left hu (by positivity)
  have hs' : 2^mU*(s+1)≤2^M := by
    change 2^mU*(s+1)≤2^(mU+L)
    rw [pow_add (2:ℕ) mU L]
    exact Nat.mul_le_mul_left _ (show s+1≤2^L by omega)
  have hR : R<r+2^M := by
    dsimp [R,rU]
    rw [Nat.mul_add, mul_one] at hs'
    omega
  have hmod : R%2^m=r%2^m := by
    dsimp only [R,rU]
    rw [add_multiple_mod _ _ _ _ (dyadic_div m mU (show m ≤ mU by dsimp [mU];omega)),
      add_multiple_mod _ _ _ _ (dvd_refl _)]
  refine ⟨M,R,M+3,M+3,hm,bound,hr,hR,hmod,le_rfl,rfl,?_⟩
  intro v
  have he : R+2^M*v=r+2^m*u+2^(m+U)*(s+2^L*v) := by
    dsimp [R,rU,M,mU]
    rw [pow_add (2:ℕ) (m+U) L]
    ring
  constructor
  · rw [show M+3=mU+3+L by dsimp [M];omega]
    exact hl v
  · rw [he,show M+3=L+(m+3+U) by dsimp [M,mU];omega]
    have hpad := congrArg (shortcutStep^[L]) (hup (s+2^L*v))
    simpa only [iterate_add_apply] using hpad

/-- The same actual donor pair, with a common physical parent clock exactly
a+M+3 and donor clocks at most a+M-1. The label is conditional on
the strict matching wallet as in the nonquantitative result. -/
def ClockReady (d M t : ℕ) : Prop :=
  ∃ l u : ℕ, 0<l ∧ 0<u ∧ l%9=1 ∧ u%9=1 ∧
    W l=81000*l ∧ W u=81000*u ∧ 2^d*l<B t ∧ 2^d*u<B t ∧
    W u<W l ∧ W l<W (B t) ∧
    (∃ I : ℕ, I≤a t+M-1 ∧
      shortcutStep^[I] l=shortcutStep^[a t+M+3] (B t)) ∧
    (∃ I : ℕ, I≤a t+M-1 ∧
      shortcutStep^[I] u=shortcutStep^[a t+M+3] (9*B t-1)) ∧
    ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
        TriplingAgreementBelowWith W P (B t) → (P (B t) ↔ P (9*B t-1))

private theorem buy (d n t M HL HU : ℕ) (hd : 2≤d) (hn : n%2=0) (hn' : d+18≤n)
    (ht : n+d+64≤t) (hHL : HL≤M+3) (hHU : HU=M+3)
    (lo : shortcutStep^[HL] (3^(a t-4)-1)=shortcutStep^[HL] (3^(a t-n)-1))
    (hi : shortcutStep^[HU] (3^(b t)-17)=shortcutStep^[HU] (3^(b t)-1)) :
    ClockReady d M t := by
  let hL := a t-n
  let hU := b t
  let eL := hL+hL%2
  let eU := hU+hU%2
  have eL' : eL=hL := by dsimp [eL,hL,a];omega
  have eU' : eU=hU+1 := by dsimp [eU,hU,b];omega
  have lowFloor : 64≤eL := by rw [eL'];dsimp [hL,a];omega
  have upFloor : 64≤eU := by rw [eU'];dsimp [hU,b];omega
  have lowRoom : eL+18+d≤a t := by rw [eL'];dsimp [hL,a];omega
  have upRoom : eU+18+d≤a t := by rw [eU'];dsimp [hU,b,a];omega
  have gap : eU+18≤eL := by rw [eU',eL'];dsimp [hU,hL,a,b];omega
  have room : eL+20≤a t := by omega
  obtain ⟨lp,lu,lf,ls,lcost,lc⟩ :=
    PurePreparedLowerAnyClock.any_clock_lower t hL HL HL d hd lowFloor lowRoom lo
  obtain ⟨up,uu,uf,us,ucost,uc⟩ :=
    PurePreparedLowerAnyClock.any_clock_upper_short t hU HU HU d hd upFloor upRoom hi
  have hj (P : ℕ → Prop) (inv : ∀ x, P x ↔ P (shortcutStep x))
      (below : TriplingAgreementBelowWith W P (B t)) :
      W (C eU)<W (C eL) ∧ W (C eL)<W (B t) ∧ (P (B t) ↔ P (9*B t-1)) :=
    PurePreparedLowerAnyClock.any_clock_joint inv t hL hU HL HL HU HU
      lowFloor upFloor gap room lo hi below
  obtain ⟨wUL,wLB,_⟩ := hj (fun _ => True) (fun _ => Iff.rfl) (by intro x hx hu hw; rfl)
  let δL := if hL%2=0 then 0 else 2-HL
  let IL := (if eL%6=0 then 21 else 28)+eL+HL+δL-(if eL%6=0 then 8 else 12)
  let δU := if hU%2=0 then 0 else 2-HU
  let IU := (if eU%6=0 then 21 else 28)+eU+HU+δU-(if eU%6=0 then 8 else 12)
  have hδL : δL=0 := by
    have h : hL%2=0 := by dsimp [eL] at eL';omega
    simp [δL,h]
  have hδU : δU=0 := by simp [δU,show 2-HU=0 by omega]
  have lcost' : IL≤a t+HL+δL-4 := lcost
  have ucost' : IU≤a t+HU+δU-4 := ucost
  let extra := M+3-HL
  have lc' : shortcutStep^[IL] (C eL)=shortcutStep^[a t+HL+δL] (B t) := lc
  have lpad : shortcutStep^[extra+IL] (C eL)=shortcutStep^[a t+M+3] (B t) := by
    have eq : a t+M+3=extra+(a t+HL+δL) := by dsimp [extra];omega
    rw [eq,iterate_add_apply,iterate_add_apply,lc']
  have uc' : shortcutStep^[IU] (C eU)=shortcutStep^[a t+HU+δU] (9*B t-1) := uc
  have uexact : shortcutStep^[IU] (C eU)=shortcutStep^[a t+M+3] (9*B t-1) := by
    rw [show a t+M+3=a t+HU+δU by omega]
    exact uc'
  exact ⟨C eL,C eU,lp,up,lu,uu,lf,uf,ls,us,wUL,wLB,
    ⟨extra+IL,by dsimp [extra];omega,lpad⟩,
    ⟨IU,by omega,uexact⟩,
    fun P inv below => (hj P inv below).2.2⟩

/-- Every residue at every dyadic depth and every odd modulus has a
cofinal progression of two distinct physical donors at actual W1,
with arbitrary prescribed shrink and a strict nested wallet.
No finite census, pointwise assertion, or original upper cutoff. -/
theorem every_residue_linear (d m N R : ℕ) (hd : 2≤d) (hN : 0<N)
    (hc : Nat.Coprime N 2) :
    ∃ M t₀ : ℕ, m≤M ∧ 4*M≤961*m+46*d+5673 ∧
      t₀<R+2^m*(2*d+83)+2^M*N ∧ ∀ v : ℕ,
      let t := t₀+2^M*N*v
      t%2^m=R%2^m ∧ t%N=R%N ∧ ClockReady d M t := by
  let n := d+18+d%2
  have hn : n%2=0 := by dsimp [n];omega
  have hn' : d+18≤n := by dsimp [n];omega
  have hn4 : 4≤n := by omega
  let r := R+2^m*(n+d+64)
  have hr : n+d+64≤r := by
    have hP : 1≤(2:ℕ)^m := by
      have h : 0<(2:ℕ)^m := by positivity
      omega
    have h := Nat.mul_le_mul_right (n+d+64) hP
    dsimp [r]
    omega
  have room : n≤a r := by unfold a;omega
  obtain ⟨M,S,HL,HU,hM,hcost,hS,hSupper,hmod,hHL,hHU,hall⟩ := nested_contacts_linear m r n hn4 room
  have hmod' : S%2^m=R%2^m := by
    rw [hmod,show r%2^m=R%2^m by dsimp [r];exact add_multiple_mod _ _ _ _ (dvd_refl _)]
  obtain ⟨q,hq,hqmod⟩ := select_phase N (2^M) S (R%N) hN
    (hc.pow_right M) (Nat.mod_lt _ hN)
  let t₀ := S+2^M*q
  have hdCost : 4*M≤961*m+46*d+5673 := by dsimp [n] at hcost;omega
  have hq' : 2^M*(q+1)≤2^M*N := Nat.mul_le_mul_left _ (by omega)
  have ht' : t₀<r+2^M*N := by
    dsimp [t₀]
    rw [Nat.mul_add, mul_one] at hq'
    omega
  have hr' : r≤R+2^m*(2*d+83) := by
    dsimp [r]
    have h := Nat.mul_le_mul_left ((2:ℕ)^m) (show n+d+64≤2*d+83 by dsimp [n];omega)
    omega
  refine ⟨M,t₀,hM,hdCost,by omega,?_⟩
  intro v
  let t := t₀+2^M*N*v
  have he : t=S+2^M*(q+N*v) := by dsimp [t,t₀];ring
  have hlow : n+d+64≤t := by dsimp [t,t₀];omega
  have mod2 : t%2^m=R%2^m := by
    rw [he,add_multiple_mod _ _ _ _ (dyadic_div m M hM),hmod']
  have modN : t%N=R%N := by
    dsimp only [t,t₀]
    rw [add_multiple_mod _ _ _ _ (dvd_mul_left N _),hqmod]
  obtain ⟨lo,hi⟩ := hall (q+N*v)
  change t%2^m=R%2^m ∧ t%N=R%N ∧ ClockReady d M t
  refine ⟨mod2,modN,buy d n t M HL HU hd hn hn' hlow hHL hHU ?_ ?_⟩
  · rw [he];exact lo
  · rw [he];exact hi

#print axioms nested_contacts_linear
#print axioms every_residue_linear
end CollatzConjecture.PurePreparedAllDepthLinear
