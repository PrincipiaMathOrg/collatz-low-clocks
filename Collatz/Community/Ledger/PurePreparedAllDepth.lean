import Collatz.Community.Ledger.PreparedAffineMerger
import Collatz.Community.Ledger.PurePreparedLowerAnyClock
import Collatz.Community.Ledger.PureDirectDyadicRefinement

namespace CollatzConjecture.PurePreparedAllDepth
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open PureUpperMersenneEntry (b)
open UniversalIntegerRelay (C)
open private select_phase add_multiple_mod from Collatz.Community.Ledger.PureDirectDyadicRefinement
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

abbrev W := EvenCoverActualParent.W

private theorem dyadic_div (m M : ℕ) (h : m≤M) : (2:ℕ)^m∣2^M := by
  refine ⟨2^(M-m),?_⟩
  rw [←pow_add,show m+(M-m)=M by omega]

private theorem lower_progression (m r n : ℕ) (room : n≤a r) :
    ∃ H s : ℕ, s<2^H ∧ ∀ v : ℕ,
      let t := r+2^m*s+2^(m+H)*v
      shortcutStep^[m+3+H] (3^(a t-4)-1)=shortcutStep^[m+3+H] (3^(a t-n)-1) := by
  obtain ⟨H,s,hs,hall⟩ := PreparedAffineMerger.prepared_progression
    (3^66) ((3^66-1)/8) (a r-4) (a r-n) 1 1 m
    (by decide +kernel) (by decide +kernel)
    (by
      have h : 0<(3:ℕ)^(a r-4) := by positivity
      omega)
    (by
      have h : 0<(3:ℕ)^(a r-n) := by positivity
      omega)
  refine ⟨H,s,hs,?_⟩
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
    ∃ H s : ℕ, s<2^H ∧ ∀ v : ℕ,
      let t := r+2^m*s+2^(m+H)*v
      shortcutStep^[m+3+H] (3^(b t)-17)=shortcutStep^[m+3+H] (3^(b t)-1) := by
  have hd : 17≤(3:ℕ)^(b r) := by
    have h := Nat.pow_le_pow_right (by decide : 1≤(3:ℕ)) (show 3≤b r by unfold b;omega)
    omega
  obtain ⟨H,s,hs,hall⟩ := PreparedAffineMerger.prepared_progression
    (3^42) ((3^42-1)/8) (b r) (b r) 17 1 m
    (by decide +kernel) (by decide +kernel) hd (by
      have h : 0<(3:ℕ)^(b r) := by positivity
      omega)
  refine ⟨H,s,hs,?_⟩
  intro v
  let w := s+2^H*v
  let t := r+2^m*s+2^(m+H)*v
  have ht : t=r+2^m*w := by dsimp [t,w];rw [pow_add];ring
  have e : b t=b r+42*(2^m*w) := by rw [ht];unfold b;omega
  change shortcutStep^[m+3+H] (3^(b t)-17)=shortcutStep^[m+3+H] (3^(b t)-1)
  rw [e,pow_add,pow_mul]
  exact hall v

/-- Construct the lower merger first, then the upper merger inside
the lower merger's entire dyadic cylinder. The clocks are uniform
on the final cylinder, not uniform over all initial precisions. -/
theorem nested_contacts (m r n : ℕ) (room : n≤a r) :
    ∃ M R HL HU : ℕ, m≤M ∧ r≤R ∧ R%2^m=r%2^m ∧
      ∀ v : ℕ, let t := R+2^M*v
      shortcutStep^[HL] (3^(a t-4)-1)=shortcutStep^[HL] (3^(a t-n)-1) ∧
      shortcutStep^[HU] (3^(b t)-17)=shortcutStep^[HU] (3^(b t)-1) := by
  obtain ⟨L,s,hs,hl⟩ := lower_progression m r n room
  let rL := r+2^m*s
  let mL := m+L
  obtain ⟨U,u,hu,hup⟩ := upper_progression mL rL
  let R := rL+2^mL*u
  let M := mL+U
  have hm : m≤M := by dsimp [M,mL];omega
  have hr : r≤R := by dsimp [R,rL];omega
  have hmod : R%2^m=r%2^m := by
    dsimp only [R,rL]
    rw [add_multiple_mod _ _ _ _ (dyadic_div m mL (show m ≤ mL by dsimp [mL];omega)),
      add_multiple_mod _ _ _ _ (dvd_refl _)]
  refine ⟨M,R,m+3+L,mL+3+U,hm,hr,hmod,?_⟩
  intro v
  have he : R+2^M*v=r+2^m*s+2^(m+L)*(u+2^U*v) := by
    dsimp [R,rL,M,mL]
    rw [pow_add (2:ℕ) (m+L) U]
    ring
  constructor
  · rw [he]
    exact hl (u+2^U*v)
  · exact hup v

/-- Physical receipts at full W1 with explicit strict nested tariffs,
both smaller by a prescribed power of two. Labels are conditional
only on the matching wallet induction hypothesis. -/
def Ready (d t : ℕ) : Prop :=
  ∃ l u : ℕ, 0<l ∧ 0<u ∧ l%9=1 ∧ u%9=1 ∧
    W l=81000*l ∧ W u=81000*u ∧ 2^d*l<B t ∧ 2^d*u<B t ∧
    W u<W l ∧ W l<W (B t) ∧
    (∃ I J : ℕ, shortcutStep^[I] l=shortcutStep^[J] (B t)) ∧
    (∃ I J : ℕ, shortcutStep^[I] u=shortcutStep^[J] (9*B t-1)) ∧
    ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
        TriplingAgreementBelowWith W P (B t) → (P (B t) ↔ P (9*B t-1))

private theorem buy (d n t HL HU : ℕ) (hd : 2≤d) (hn : n=2*(d+18))
    (ht : n+d+64≤t)
    (lo : shortcutStep^[HL] (3^(a t-4)-1)=shortcutStep^[HL] (3^(a t-n)-1))
    (hi : shortcutStep^[HU] (3^(b t)-17)=shortcutStep^[HU] (3^(b t)-1)) :
    Ready d t := by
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
  obtain ⟨lp,lu,lf,ls,_,lc⟩ :=
    PurePreparedLowerAnyClock.any_clock_lower t hL HL HL d hd lowFloor lowRoom lo
  obtain ⟨up,uu,uf,us,_,uc⟩ :=
    PurePreparedLowerAnyClock.any_clock_upper_short t hU HU HU d hd upFloor upRoom hi
  have hj (P : ℕ → Prop) (inv : ∀ x, P x ↔ P (shortcutStep x))
      (below : TriplingAgreementBelowWith W P (B t)) :
      W (C eU)<W (C eL) ∧ W (C eL)<W (B t) ∧ (P (B t) ↔ P (9*B t-1)) :=
    PurePreparedLowerAnyClock.any_clock_joint inv t hL hU HL HL HU HU
      lowFloor upFloor gap room lo hi below
  obtain ⟨wUL,wLB,_⟩ := hj (fun _ => True) (fun _ => Iff.rfl) (by intro x hx hu hw; rfl)
  exact ⟨C eL,C eU,lp,up,lu,uu,lf,uf,ls,us,wUL,wLB,⟨_,_,lc⟩,⟨_,_,uc⟩,
    fun P inv below => (hj P inv below).2.2⟩

/-- Every residue at every dyadic depth and every odd modulus has a
cofinal progression of two distinct physical donors at actual W1,
with arbitrary prescribed shrink and a strict nested wallet.
No finite census, pointwise assertion, or original upper cutoff. -/
theorem every_residue (d m N R : ℕ) (hd : 2≤d) (hN : 0<N)
    (hc : Nat.Coprime N 2) :
    ∃ M t₀ : ℕ, m≤M ∧ ∀ v : ℕ,
      let t := t₀+2^M*N*v
      t%2^m=R%2^m ∧ t%N=R%N ∧ Ready d t := by
  let n := 2*(d+18)
  let r := R+2^m*(n+d+64)
  have hr : n+d+64≤r := by
    have hP : 1≤(2:ℕ)^m := by
      have h : 0<(2:ℕ)^m := by positivity
      omega
    have h := Nat.mul_le_mul_right (n+d+64) hP
    dsimp [r]
    omega
  have room : n≤a r := by unfold a;omega
  obtain ⟨M,S,HL,HU,hM,hS,hmod,hall⟩ := nested_contacts m r n room
  have hmod' : S%2^m=R%2^m := by
    rw [hmod,show r%2^m=R%2^m by dsimp [r];exact add_multiple_mod _ _ _ _ (dvd_refl _)]
  obtain ⟨q,hq,hqmod⟩ := select_phase N (2^M) S (R%N) hN
    (hc.pow_right M) (Nat.mod_lt _ hN)
  let t₀ := S+2^M*q
  refine ⟨M,t₀,hM,?_⟩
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
  change t%2^m=R%2^m ∧ t%N=R%N ∧ Ready d t
  refine ⟨mod2,modN,buy d n t HL HU hd rfl hlow ?_ ?_⟩
  · rw [he];exact lo
  · rw [he];exact hi

#print axioms nested_contacts
#print axioms every_residue
end CollatzConjecture.PurePreparedAllDepth
