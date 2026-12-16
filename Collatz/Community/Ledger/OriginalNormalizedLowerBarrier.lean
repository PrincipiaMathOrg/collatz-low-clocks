import Collatz.Community.Ledger.SparsePhysicalTernary
import Collatz.Community.Ledger.OriginalSinglePairRankDescent

/-! # A barrier at the normalized fourth lower iterate

At a sparse parent `B=10+144*k`, the fourth iterate is `x=2+27*k`.
A ternary address forces any path from either arm of a genuinely cheaper
admitted parent to this precise endpoint to have many odd steps. Each address
occurs cofinally on the actual sparse support at every fixed primary depth.
-/
namespace CollatzConjecture.OriginalNormalizedLowerBarrier

open Function
open SparsePhysicalBinary (parent transverse)
open TriplingMersenneSupport (S paperRequests)
open OneFamilyChainEndToEnd (V)
open OriginalSinglePairRankDescent (Paid)
open TriplingPhysicalBitHorizonWords (Route odds offset itinerary route_iff)
open TriplingInverseWordFirstAddress (Address address_iff_source positive_source)
open TriplingOneFamilySparseRequests (rank_at_sparse sparse_profile)
local notation "T" => shortcutStep

private theorem shift_source {N k y : ℕ} {w : List Bool} (deep : 3^(N+1)∣k)
    (small : odds w≤N) (yp : 0<y) (route : Route w y (transverse k)) (nonempty : 0<w.length) :
    ∃ r, 0<r ∧ Route w r 2 ∧ y≡r [MOD 81] ∧ y≡r [MOD 2] ∧
      transverse k*r≤2*y ∧ 3^(odds w)*y=3^(odds w)*r+2^w.length*(27*k) := by
  obtain ⟨t,kt⟩:=deep
  let s:=3^(N-odds w)*t
  have fact : (3:ℕ)^N=3^(odds w)*3^(N-odds w) := by rw [←pow_add,Nat.add_sub_of_le small]
  have scale : 27*k=3^(odds w)*(81*s) := by rw [kt,pow_succ,fact];dsimp only [s];ring
  have cong : transverse k≡2 [MOD 3^(odds w)] := by
    change 2+27*k≡2 [MOD 3^(odds w)];rw [scale];simp [Nat.ModEq]
  have addr := (address_iff_source w (by change 0<2+27*k;omega)).mpr ⟨y,yp,route⟩
  have ca : Address w 2 := by
    unfold Address at addr ⊢
    exact (cong.mul_left (2^w.length)).symm.trans addr
  obtain ⟨r,rp,center⟩:=positive_source w (by decide : 0<2) ca
  have ey:=(route_iff w y (transverse k)).mp route
  have er:=(route_iff w r 2).mp center
  have delta : 3^(odds w)*y=3^(odds w)*r+2^w.length*(27*k) := by
    apply Nat.add_right_cancel (m:=offset w)
    calc 3^(odds w)*y+offset w = 2^w.length*transverse k := ey.symm
         _ = 2^w.length*2+2^w.length*(27*k) := by change 2^w.length*(2+27*k)=_;ring
         _ = (3^(odds w)*r+2^w.length*(27*k))+offset w := by rw [er];ring
  have yform : y=r+2^w.length*(81*s) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<(3:ℕ)^(odds w))
    rw [delta,scale];ring
  have tern : y≡r [MOD 81] := by rw [yform,show 2^w.length*(81*s)=81*(2^w.length*s) by ring];simp [Nat.ModEq]
  have bin : y≡r [MOD 2] := by
    obtain ⟨h,hh⟩:=dvd_pow_self 2 nonempty.ne'
    rw [yform,hh,show 2*h*(81*s)=2*(h*(81*s)) by ring];simp [Nat.ModEq]
  have mono:=Nat.mul_le_mul_right (offset w) (show 2≤transverse k by change 2≤2+27*k;omega)
  have m : 3^(odds w)*(transverse k*r) ≤ 3^(odds w)*(2*y) := by
    nlinarith only [congrArg (transverse k*·) er,congrArg (2*·) ey,mono]
  exact ⟨r,rp,center,tern,bin,Nat.le_of_mul_le_mul_left m (by positivity),delta⟩

private theorem suffix (j : ℕ) : shortcutSlope j 2≤2^j := by
  induction j using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    rw [show n+2=2+n by omega,shortcutSlope_add,show T^[2] 2=2 by decide,
      show shortcutSlope 2 2=3 by decide,pow_add]
    exact Nat.mul_le_mul (by decide) ih

private theorem center_rate {r p a b : ℕ} {w : List Bool} (toTwo : Route w r 2)
    (first : ∀ i : Fin p, T^[i.val] r≠2) (atp : T^[p] r=2)
    (gain : a*shortcutSlope p r≤b*2^p) : a*3^(odds w)≤b*2^w.length := by
  obtain ⟨hit,count⟩:=itinerary toTwo
  have long : p≤w.length := by by_contra! bad;exact first ⟨_,bad⟩ hit
  obtain ⟨j,clock⟩:=Nat.exists_eq_add_of_le long
  rw [←count,←shortcutSlope_eq_three_pow,clock,shortcutSlope_add,atp,pow_add]
  calc a*(shortcutSlope p r*shortcutSlope j 2) = (a*shortcutSlope p r)*shortcutSlope j 2 := by ring
       _ ≤ (b*2^p)*2^j := Nat.mul_le_mul gain (suffix j)
       _ = _ := by ring

private theorem cheaper_is_sparse {k c : ℕ} (sp : S (parent k))
    (paid : Paid (parent k) c) (near : transverse k≤18*c) : S c ∧ c<parent k := by
  obtain ⟨cp,_,fee⟩:=paid
  have base : V (parent k)=parent k := rank_at_sparse sp
  rw [base] at fee
  have mem : S c := by
    by_contra no
    have rc : V c=1769481*c := by
      unfold V TriplingOneFamilySparseRequests.rank
      rw [ite_eq_right (show ¬(TriplingOneFamilySparseRequests.sparse Nat.size paperRequests c=true) from no)]
    rw [rc] at fee
    change 2+27*k≤18*c at near
    change 1769481*c<10+144*k at fee
    omega
  exact ⟨mem,(show V c=c from rank_at_sparse mem) ▸ fee⟩

/-- No clock bound is imposed. Each affordable arm reaching the normalized
lower endpoint must use strictly more than the prescribed number of odd steps. -/
theorem odd_cost {N k c y : ℕ} {w : List Bool} (deep : 3^(N+1)∣k)
    (live : S (parent k)) (paid : Paid (parent k) c) (arm : y=c ∨ y=9*c-1)
    (path : Route w y (transverse k)) : N<odds w := by
  by_contra! small
  have cp:=paid.1
  have admitted:=paid.2.1
  have yp : 0<y := by rcases arm with h|h <;> omega
  have yu : y≤9*c := by rcases arm with h|h <;> omega
  have ne : 0<w.length := by
    by_contra! zero
    have emp : w=[] := List.length_eq_zero_iff.mp (by omega)
    rw [emp] at path
    change y=2+27*k at path
    rcases arm with h|h <;> omega
  obtain ⟨r,rp,center,tern,bin,bound,eqn⟩:=shift_source deep small yp path ne
  have large:=Nat.le_mul_of_pos_right (transverse k) rp
  obtain ⟨sc,smaller⟩:=cheaper_is_sparse live paid (by omega)
  have profile : c%144=10 := sparse_profile sc
  have coarse : c<10+144*k := smaller
  change (2+27*k)*r≤2*y at bound
  change y%81=r%81 at tern
  change y%2=r%2 at bin
  rcases arm with h|h
  · subst y
    have limit : r≤10 := by
      by_contra! hi
      have b:=Nat.mul_le_mul_left (2+27*k) (show 11≤r by omega)
      omega
    have anchor : r=10 := by omega
    subst r
    have fee:=center_rate (p:=4) (a:=16) (b:=3) center (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have grow:=Nat.mul_le_mul_right (9*k) fee
    have contradiction : 3^(odds w)*(10+144*k)≤3^(odds w)*c := by
      rw [eqn]
      nlinarith only [grow]
    exact (Nat.not_le_of_gt coarse) (Nat.le_of_mul_le_mul_left contradiction (by positivity))
  · subst y
    have limit : r≤96 := by
      by_contra! hi
      have b:=Nat.mul_le_mul_left (2+27*k) (show 97≤r by omega)
      omega
    have anchor : r=89 := by omega
    subst r
    have fee:=center_rate (p:=20) (a:=48) (b:=1) center (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have grow:=Nat.mul_le_mul_right (27*k) fee
    have contradiction : 3^(odds w)*(89+1296*k)≤3^(odds w)*(9*c-1) := by
      rw [eqn]
      nlinarith only [grow]
    have fin:=Nat.le_of_mul_le_mul_left contradiction (by positivity)
    omega

/-- The original parent attains the least rank among admitted parents from which
either arm reaches this endpoint within the given odd-step budget. -/
theorem least_rank {N k : ℕ} (budget : 0<N) (deep : 3^(N+1)∣k) (live : S (parent k)) :
    (∃ w, odds w≤N ∧ Route w (parent k) (transverse k)) ∧
    ∀ {c y : ℕ} {w : List Bool}, 0<c → c%9=1 → (y=c ∨ y=9*c-1) →
      Route w y (transverse k) → odds w≤N → V (parent k)≤V c := by
  constructor
  · refine ⟨[false,true,false,false],?_,?_⟩
    · change 1≤N
      omega
    · change Route [false,true,false,false] (10+144*k) (2+27*k)
      exact ⟨5+72*k,by omega,8+108*k,by omega,4+54*k,by omega,2+27*k,by omega,rfl⟩
  · intro c y w pos admitted arm path cheap
    by_contra! lower
    exact (odd_cost deep live ⟨pos,admitted,lower⟩ arm path).not_ge cheap

private theorem physical_word (j y : ℕ) : ∃ w, w.length=j ∧ Route w y (T^[j] y) := by
  induction j generalizing y with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ j ih =>
    obtain ⟨w,early,tail⟩:=ih (T y)
    rw [iterate_succ_apply]
    by_cases h : Even y
    · refine ⟨false::w,by simp [early],T y,?_,tail⟩
      rw [shortcutStep,ite_eq_left h];rw [Nat.even_iff] at h;omega
    · refine ⟨true::w,by simp [early],T y,?_,tail⟩
      rw [shortcutStep,ite_eq_right h];rw [Nat.even_iff] at h;omega

/-- The obstruction is cofinal on genuine sparse inputs at each specified
primary tower depth, for arbitrary independent backward clocks up to `N`. -/
theorem cofinal (N L cutoff : ℕ) : ∃ k>cutoff, S (parent k) ∧ 3^(N+1)∣k ∧
    (∃ v, Odd v ∧ 243*k+17=2^L*v) ∧
    ∀ c, Paid (parent k) c → ∀ j≤N,
      T^[j] c≠transverse k ∧ T^[j] (9*c-1)≠transverse k := by
  obtain ⟨k,v,e,large,_,odd,_,mass,_,phase,sp⟩:=SparsePhysicalTernary.parameter_class L (N+1) 0 cutoff
  have deep : 3^(N+1)∣k := Nat.modEq_zero_iff_dvd.mp phase
  refine ⟨k,large,sp,deep,⟨v,odd,mass⟩,?_⟩
  intro c paid j within
  have exclude (y : ℕ) (side : y=c ∨ y=9*c-1) (hit : T^[j] y=transverse k) : False := by
    obtain ⟨w,size,route⟩:=physical_word j y
    rw [hit] at route
    have fee:=odd_cost deep sp paid side route
    have cap:=(TriplingPhysicalBitHorizonWords.odds_le w).trans (show w.length≤N by rw [size];exact within)
    omega
  exact ⟨exclude c (Or.inl rfl),exclude _ (Or.inr rfl)⟩

#print axioms odd_cost
#print axioms least_rank
#print axioms cofinal
end CollatzConjecture.OriginalNormalizedLowerBarrier
