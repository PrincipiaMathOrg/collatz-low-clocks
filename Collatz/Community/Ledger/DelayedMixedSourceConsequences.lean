import Collatz.Community.Ledger.DelayedMixedSource
import Mathlib.FieldTheory.Finite.Basic

/-! Quantitative and pointwise consequences of the delayed ordinary merger. -/

namespace CollatzConjecture.DelayedMixedSourceShare
open Finset FullHorizonOccupancy FullHorizonShare DelayedMixedSource
open private A Q W lower span from Collatz.Community.Ledger.TriplingDelayedVisitorStrictShare
open private N M J row paid_ray from Collatz.Community.Ledger.TriplingDelayedVisitorShare
set_option maxHeartbeats 280000
set_option maxRecDepth 10000

/-- Physical parents with a genuinely mixed row-zero source and an ordinary
smaller visitor even though the source stays high throughout its binary horizon. -/
noncomputable def parents (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter fun B => TriplingMersenneSupport.S B ∧
    Live (4*B-1) ∧ OddRunThirdVisitor.Remaining (4*B-1) ∧
    Handled (4*B-1) ∧ MeetsSmaller (4*B-1)

private theorem transfer (m X : ℕ) (bound : 2^(m+227) ≤ X) :
    tot dyadicBarrier m ≤ 4*(parents X).card := by
  classical
  apply (lower m).trans
  apply Nat.mul_le_mul_left
  have linear {n : ℕ} (hn : n∈W m) : ∃ v, n=A+Q*v := by
    have eq := (mem_filter.mp hn).2.1
    change n%Q=A%Q at eq
    rw [show A%Q=A by decide +kernel] at eq
    exact ⟨n/Q,(Nat.mod_add_div n Q).symm.trans (by rw [eq])⟩
  apply card_le_card_of_injOn (fun n => (n+1)/4)
  · intro n hn
    have live := (mem_filter.mp hn).2.2
    have res := (mem_filter.mp hn).2.1
    obtain ⟨v,shape⟩ := linear hn
    let y := 472+729*v
    let j := J+2^180*y
    have rel : n=N+M*y := by rw [shape]; dsimp only [y]; norm_num [A,Q,N,M]; ring
    have en : n=src j := by rw [rel]; dsimp only [src,j]; norm_num [N,M,J]; ring
    have srcEq : n=4*par j-1 := by clear * - en; unfold src at en; unfold par; omega
    have ix : (n+1)/4=par j := by clear * - srcEq; unfold par at srcEq ⊢; omega
    have cert : Handled n := ⟨j,en,paid_ray y⟩
    have dy : n%131072=73895 := res.of_dvd (by decide +kernel : 131072 ∣ Q)
    have ter : n%2187=21 := res.of_dvd (by decide +kernel : 2187 ∣ Q)
    have sp := (row rel live).1
    change TriplingMersenneSupport.S (10+144*(2*j)) at sp
    rw [show 10+144*(2*j)=par j by clear * - j; unfold par; omega] at sp
    change (n+1)/4∈parents X
    rw [ix]
    have nb := (span hn).2.le.trans bound
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by clear * - nb srcEq; unfold par at *; omega),sp,?_⟩
    rw [←srcEq]
    exact ⟨live,old_remaining dy ter,cert,ordinary cert⟩
  · intro n hn n' hn' eq
    have h₁ : n%4=3 := (mem_filter.mp hn).2.1.of_dvd (by decide +kernel : 4 ∣ Q)
    have h₂ : n'%4=3 := (mem_filter.mp hn').2.1.of_dvd (by decide +kernel : 4 ∣ Q)
    change (n+1)/4=(n'+1)/4 at eq
    clear * - h₁ h₂ eq
    omega

theorem positive_share (X : ℕ) (hX : 2^227 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^232*(parents X).card := by
  classical
  have nx : X≠0 := (lt_of_lt_of_le (by positivity : 0<(2:ℕ)^227) hX).ne'
  have logx : 227 ≤ X.log2 := (Nat.le_log2 nx).mpr hX
  let m := X.log2-227
  have em : m+227=X.log2 := by dsimp only [m]; omega
  have hx : 2^(m+227) ≤ X := em ▸ Nat.log2_self_le nx
  have w := transfer m X hx
  have s := SymmetricShare.sparse_le_tot X ((by decide +kernel : 51208120046 ≤ 2^227).trans hX)
  have mult := tot_add_le dyadicBarrier m 232
  rw [show m+232=X.log2+5 by omega] at mult
  calc
    _ ≤ 18822*(6*(2^232*(4*(parents X).card))) :=
      s.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (mult.trans (Nat.mul_le_mul_left _ w))))
    _ = _ := by ring

#print axioms positive_share
end CollatzConjecture.DelayedMixedSourceShare

namespace CollatzConjecture.DelayedMixedSourceHeights
open DelayedMixedSource FullHorizonOccupancy
set_option maxHeartbeats 280000
set_option maxRecDepth 12000

/-- A common return period of the binary and ternary addresses.
It is sufficient; minimality of this period is unnecessary. -/
def period : ℕ := 2^103*354294

theorem period_pos : 0 < period := by decide +kernel

private theorem three_returns (m : ℕ) : 3^(period*m) ≡ 1 [MOD 2^104] := by
  have phi : (2^104).totient = 2^103 := by
    rw [Nat.totient_prime_pow Nat.prime_two (by decide : 0 < 104)]
    norm_num
  have base := Nat.ModEq.pow_totient (by decide : Nat.Coprime 3 (2^104))
  rw [phi] at base
  change 3^((2^103*354294)*m) ≡ 1 [MOD 2^104]
  rw [Nat.mul_assoc,pow_mul]
  simpa only [one_pow] using base.pow (354294*m)

private theorem two_returns (m : ℕ) : 2^(period*m) ≡ 1 [MOD 531441] := by
  have base : 2^354294 ≡ 1 [MOD 531441] := by decide +kernel
  change 2^((2^103*354294)*m) ≡ 1 [MOD 531441]
  rw [Nat.mul_comm (2^103) 354294,Nat.mul_assoc,pow_mul]
  simpa only [one_pow] using base.pow (2^103*m)

private theorem preserve_old {n u : ℕ} (d : n%131072=73895) (d' : u%131072=73895)
    (ter : u ≡ n [MOD 2187]) (old : OddRunThirdVisitor.Remaining n) :
    OddRunThirdVisitor.Remaining u := by
  have dy : u ≡ n [MOD 131072] := d'.trans d.symm
  have both : u ≡ n [MOD 286654464] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 131072 2187)).mp ⟨dy,ter⟩
  have mods (m) (hm : m ∣ 286654464) : u%m=n%m := both.of_dvd hm
  obtain ⟨basic,short,rest⟩ := old.1
  constructor
  · refine ⟨?_,?_,?_⟩
    · unfold MixedResidueCandidate at basic ⊢
      simpa only [mods 16 (by decide),mods 9 (by decide),mods 81 (by decide),
        mods 729 (by decide),mods 2187 (by decide)] using basic
    · rw [mods 4096 (by decide)]; exact short
    · intro c hc
      have divs : ∀ a ∈ additionalShortcutMergers, a.modulus ∣ 286654464 := by decide +kernel
      rw [mods _ (divs c hc)]; exact rest c hc
  · rintro ⟨r,v,t,_,hp,phase,en⟩
    cases r with
    | zero => norm_num at phase en; clear * - d' en phase hp; omega
    | succ r =>
      have shape : 2^(r+1+3)*v=16*(2^r*v) := by rw [show r+1+3=r+4 by omega,pow_add]; ring
      rw [shape] at en
      clear * - d' en hp
      omega

private theorem dyadic {j : ℕ} (p : DelayedTwentyOneVisitor.Paid (2*j)) : (src j)%131072=73895 := by
  obtain ⟨_,_,_,_,z,_,_,_,_,lb⟩ := p
  have eq : src j+1 = (15334330464565141671+131072*(2^47*z))+1 := calc
    _ = 4*(10+144*(2*j)) := by unfold src; ring
    _ = _ := by rw [lb]; ring
  rw [Nat.add_right_cancel eq,Nat.add_mul_mod_self_left]

/-- Starting at a supplied receipt, increase only the later odd-run height.
The cofactor is exactly the originally supplied w along the entire progression. -/
theorem lift_seed {j r w t : ℕ} (hr : 41 ≤ r) (wp : 0 < w)
    (run : 77+2187*j=2^(r+21)*w) (phase : 3^r*w=8571+2^104*t)
    (old : OddRunThirdVisitor.Remaining (src j)) (m : ℕ) :
    let R := r+period*m
    ∃ j' t', j ≤ j' ∧ 77+2187*j'=2^(R+21)*w ∧ 3^R*w=8571+2^104*t' ∧
      OddRunThirdVisitor.Remaining (src j') ∧ Handled (src j') ∧
      MeetsSmaller (src j') ∧ (∀ f, w < 2^f → 2*f ≤ R+21 → Live (src j')) := by
  intro R
  have rise : r ≤ R := Nat.le_add_right _ _
  have pow3 : 3^R*w ≡ 3^r*w [MOD 2^104] := by
    dsimp only [R]; rw [pow_add]
    simpa only [mul_one] using (((three_returns m).mul_left (3^r)).mul_right w)
  have ph0 : 3^r*w ≡ 8571 [MOD 2^104] := by rw [phase]; change _%_=_%_; omega
  have rem3 : (3^R*w)%(2^104)=8571 := pow3.trans ph0
  let t' := (3^R*w)/(2^104)
  have phase' : 3^R*w=8571+2^104*t' := by
    have eq := Nat.mod_add_div (3^R*w) (2^104)
    clear * - rem3 eq
    dsimp only [t']; omega
  let a := 2^(r+21)*w
  let b := 2^(R+21)*w
  have pow2 : b ≡ a [MOD 531441] := by
    dsimp only [a,b,R]
    rw [show r+period*m+21=(r+21)+period*m by omega,pow_add]
    simpa only [mul_one] using (((two_returns m).mul_left (2^(r+21))).mul_right w)
  have grows : a ≤ b := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide) (by omega))
  let delta := b/531441-a/531441
  have dif : b=a+531441*delta := by
    have eq1 := Nat.mod_add_div a 531441
    have eq2 := Nat.mod_add_div b 531441
    change b%531441=a%531441 at pow2
    have rat : a/531441 ≤ b/531441 := Nat.div_le_div_right grows
    clear * - eq1 eq2 pow2 rat
    dsimp only [delta]; omega
  let j' := j+243*delta
  have run' : 77+2187*j'=2^(R+21)*w := by
    change 77+2187*j = a at run
    change 77+2187*j'=b
    clear * - run dif
    dsimp only [j']; omega
  have pay := DelayedTwentyOneVisitor.paid_of_phase hr wp run phase
  have pay' := DelayedTwentyOneVisitor.paid_of_phase (hr.trans rise) wp run' phase'
  have ter : src j' ≡ src j [MOD 2187] := by
    change (src j')%2187=(src j)%2187
    dsimp only [src,j']; omega
  have mixed := preserve_old (dyadic pay) (dyadic pay') ter old
  have hit : Handled (src j') := ⟨j',rfl,pay'⟩
  exact ⟨j',t',Nat.le_add_right _ _,run',phase',mixed,hit,ordinary hit,
    fun f bound room => live_of_bound wp run' bound room⟩

/-- Every cofactor window contains a single w that works unchanged at every
height in an infinite arithmetic progression starting at the prescribed r. -/
theorem fixed_cofactor_grid (r b : ℕ) (hr : 41 ≤ r) :
    ∃ w, b < w ∧ w ≤ b+2^104*531441 ∧ ∀ m : ℕ,
      let R := r+period*m
      ∃ j t, 77+2187*j=2^(R+21)*w ∧ 3^R*w=8571+2^104*t ∧
        OddRunThirdVisitor.Remaining (src j) ∧ Handled (src j) ∧ MeetsSmaller (src j) ∧
        (∀ f, w < 2^f → 2*f ≤ R+21 → Live (src j)) := by
  obtain ⟨w,j,t,bw,wb,run,phase,old,_⟩ := block r b hr
  refine ⟨w,bw,wb,fun m => ?_⟩
  obtain ⟨u,v,_,run',phase',old',hit,meet,live⟩ :=
    lift_seed hr (show 0 < w by omega) run phase old m
  exact ⟨u,v,run',phase',old',hit,meet,live⟩

#print axioms fixed_cofactor_grid

#print axioms lift_seed
end CollatzConjecture.DelayedMixedSourceHeights

namespace CollatzConjecture.MixedOrbitGate
open Function DelayedMixedSource
open private odd_tower iter_pos from Collatz.Community.Ledger.TriplingForwardEndpointResidual
open private step_odd from Collatz.Community.Ledger.TriplingSynchronizedCollateralReturn
set_option maxHeartbeats 500000

/-- Test a supplied trajectory value U against the original start n.
The finite loop only uses its binary length and arithmetic. -/
def gate (n U : ℕ) : Bool :=
  (List.range ((U+1).log2+1)).any fun r =>
    let w := (U+1)/2^(r+21)
    decide (U+1=2^(r+21)*w ∧ 3^r*w%2^104=8571 ∧ 1 < 2^r*w ∧ 2^r*w ≤ n)

private theorem gate_iff (n U : ℕ) : gate n U=true ↔ ∃ r w t : ℕ,
    0 < w ∧ U+1=2^(r+21)*w ∧ 3^r*w=8571+2^104*t ∧ 1 < 2^r*w ∧ 2^r*w ≤ n := by
  simp only [gate,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨r,_,run,ph,up,fee⟩
    let w := (U+1)/2^(r+21)
    change 1 < 2^r*w at up
    have wp : 0 < w := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at up
    refine ⟨r,w,(3^r*w)/2^104,wp,run,?_,up,fee⟩
    have eq := Nat.mod_add_div (3^r*w) (2^104)
    change (3^r*w)%(2^104)=8571 at ph
    clear * - ph eq; omega
  · rintro ⟨r,w,t,wp,run,phase,up,fee⟩
    have lower := (Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ r+21 by omega)).trans
      (Nat.le_mul_of_pos_right (2^(r+21)) wp)
    rw [←run] at lower
    have log := (Nat.le_log2 (by omega : U+1≠0)).mpr lower
    have div : (U+1)/2^(r+21)=w := by
      rw [run,Nat.mul_div_cancel_left _ (by positivity)]
    refine ⟨r,by omega,?_⟩
    rw [div]
    exact ⟨run,by clear * - phase; omega,up,fee⟩

def Seen (n : ℕ) := ∃ h, gate n (shortcutStep^[h] n)=true

/-- A successful observation constructs the smaller visit at n's actual scale. -/
theorem ordinary_of_seen {n : ℕ} (seen : Seen n) : MeetsSmaller n := by
  obtain ⟨h,test⟩ := seen
  obtain ⟨r,w,t,wp,run,phase,up,fee⟩ := (gate_iff ..).mp test
  have pre : shortcutStep^[h] n=2^(r+21)*w-1 := by clear * - run; omega
  have meet : shortcutStep^[104+(r+21)+h] n = shortcutStep^[104+r] (2^r*w-1) := by
    rw [iterate_add_apply,pre,iterate_add_apply,odd_tower (r+21) w wp,
      iterate_add_apply,odd_tower r w wp,pow_add]
    rw [show 3^r*3^21*w=3^21*(3^r*w) by ring,phase]
    exact TwentyOneVisitor.tail t
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate (104+(r+21)+h) n
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate (104+r) (2^r*w-1)
  exact ⟨_,i,j,by omega,by omega,hi.trans (meet.trans hj.symm)⟩

/-- The fixed seven-step source receipts are a subset of the observation rule. -/
theorem seen_of_handled {n : ℕ} (handled : Handled n) : Seen n := by
  obtain ⟨j,rfl,pay⟩ := handled
  obtain ⟨u,r,w,t,z,eq,up,run,phase,_⟩ := pay
  have uj : u=j := by clear * - eq; omega
  subst u
  have wp : 0 < w := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at up
  have head : shortcutStep^[2] (src j)=9*(10+144*(2*j))-1 := by
    clear * - j
    change shortcutStep (shortcutStep (39+1152*j))=_
    rw [show 39+1152*j=2*(19+576*j)+1 by omega,step_odd,
      show 3*(19+576*j)+2=2*(29+864*j)+1 by omega,step_odd]
    omega
  refine ⟨7,(gate_iff ..).mpr ⟨r,w,t,wp,?_,phase,by clear * - up; omega,?_⟩⟩
  · rw [show 7=5+2 by decide,iterate_add_apply,head,DelayedTwentyOneVisitor.upper_five]
    clear * - run; omega
  · have cost := (clocks wp run phase).1
    clear * - cost up
    unfold par at cost
    unfold src; omega

private theorem ordinary_of_not_live {n : ℕ} (pos : 0 < n) (bad : ¬FullHorizonOccupancy.Live n) :
    MeetsSmaller n := by
  by_contra no
  apply bad
  refine ⟨pos,fun i _ => ?_⟩
  by_contra! low
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate i n
  exact no ⟨shortcutStep^[i] n,j,0,iter_pos i n pos,low,by simpa only [iterate_zero_apply] using hj⟩

def Residual (n : ℕ) := OddRunThirdVisitor.Remaining n ∧ FullHorizonOccupancy.Live n ∧ ¬Seen n

theorem collatz_iff_residual :
    (∀ n : ℕ, 0 < n → ∃ i, collatzStep^[i] n=1) ↔
    ∀ n : ℕ, 1 < n → Residual n → MeetsSmaller n := by
  constructor
  · intro all n pos _; exact mixed_descent_of_collatz all n pos
  · intro rest
    apply OddRunThirdVisitor.collatz_iff_remaining.mpr
    intro n pos old
    by_cases g : Seen n
    · exact ordinary_of_seen g
    · by_cases live : FullHorizonOccupancy.Live n
      · exact rest n pos ⟨old,live,g⟩
      · exact ordinary_of_not_live (by omega) live

theorem strict_cofinal (N : ℕ) : ∃ n>N, FullHorizonOccupancy.Live n ∧
    OddRunThirdVisitor.Remaining n ∧ ¬Residual n := by
  obtain ⟨j,r,w,t,_,large,_,_,live,old,hit,_⟩ := cofinal_live_removed N
  exact ⟨src j,large,live,old,fun h => h.2.2 (seen_of_handled hit)⟩

#print axioms ordinary_of_seen
#print axioms collatz_iff_residual
#print axioms strict_cofinal
end CollatzConjecture.MixedOrbitGate

namespace CollatzConjecture.DelayedMixedSourceShare
open Finset FullHorizonOccupancy

/-- Members of the original sparse set with a live, genuinely mixed row-zero
source cleared by the observation rule. -/
noncomputable def removedParents (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter fun B => TriplingMersenneSupport.S B ∧
    Live (4*B-1) ∧ OddRunThirdVisitor.Remaining (4*B-1) ∧ ¬MixedOrbitGate.Residual (4*B-1)

theorem positive_share_removed (X : ℕ) (hX : 2^227 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^232*(removedParents X).card := by
  classical
  apply (positive_share X hX).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro B h
  obtain ⟨cap,sparse,live,old,handled,_⟩ := mem_filter.mp (show B∈parents X from h)
  exact mem_filter.mpr ⟨cap,sparse,live,old,fun res => res.2.2 (MixedOrbitGate.seen_of_handled handled)⟩

#print axioms positive_share_removed
end CollatzConjecture.DelayedMixedSourceShare
