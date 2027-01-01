import Collatz.Community.Ledger.OddRunThirdVisitor
import Collatz.Community.Ledger.TriplingDelayedVisitorCofinal
import Collatz.Community.Ledger.TriplingDelayedVisitorStrictShare

/-! An ordinary smaller orbit joins a row-zero source after its seven-step head.
The original run of this source has length three. The later run has freely
prescribed height and provides a distinct variable-clock merger. -/
namespace CollatzConjecture.DelayedMixedSource
open Function FullHorizonOccupancy TriplingOneFamilySparseRequests
open private odd_tower from Collatz.Community.Ledger.TriplingForwardEndpointResidual
open private solve_mul odd_then_reserve reserve_growth from Collatz.Community.Ledger.TriplingFixedHeightSparse
open private head_seven from Collatz.Community.Ledger.TriplingDelayedVisitorCofinal
open private step_odd from Collatz.Community.Ledger.TriplingSynchronizedCollateralReturn
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def src (j : ℕ) := 39+1152*j
def par (j : ℕ) := 10+288*j

/-- The same visitor and the same original wallet buy an actual common iterate. -/
theorem clocks {j r w t : ℕ} (wp : 0 < w) (run : 77+2187*j=2^(r+21)*w)
    (phase : 3^r*w=8571+2^104*t) :
    196609*(2^r*w-1) ≤ par j ∧
    shortcutStep^[104+(r+21)+7] (src j) = shortcutStep^[104+r] (2^r*w-1) := by
  have sc : 77+2187*j=2097152*(2^r*w) := by rw [run,pow_add]; ring
  constructor
  · unfold par; omega
  · have head : shortcutStep^[2] (src j)=9*(10+144*(2*j))-1 := by
      change shortcutStep (shortcutStep (39+1152*j))=_
      rw [show 39+1152*j=2*(19+576*j)+1 by omega,step_odd,
        show 3*(19+576*j)+2=2*(29+864*j)+1 by omega,step_odd]
      omega
    have seven : shortcutStep^[7] (src j)=2^(r+21)*w-1 := by
      rw [show 7=5+2 by decide,iterate_add_apply,head,DelayedTwentyOneVisitor.upper_five]
      omega
    rw [iterate_add_apply,seven,iterate_add_apply,odd_tower (r+21) w wp,
      iterate_add_apply,odd_tower r w wp,pow_add]
    rw [show 3^r*3^21*w=3^21*(3^r*w) by ring,phase]
    exact TwentyOneVisitor.tail t

def Handled (n : ℕ) := ∃ j, n=src j ∧ DelayedTwentyOneVisitor.Paid (2*j)

theorem ordinary {n : ℕ} (hit : Handled n) : MeetsSmaller n := by
  obtain ⟨j,rfl,pay⟩ := hit
  obtain ⟨u,r,w,t,z,eq,ap,run,phase,_⟩ := pay
  have ju : u=j := by clear * - eq; omega
  subst u
  have wp : 0 < w := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ap
  obtain ⟨cost,meet⟩ := clocks wp run phase
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate (104+(r+21)+7) (src j)
  obtain ⟨l,hl⟩ := exists_collatzIterate_eq_shortcutIterate (104+r) (2^r*w-1)
  exact ⟨_,i,l,ap,by clear * - cost; unfold par at cost; unfold src; omega,hi.trans (meet.trans hl.symm)⟩

def Remaining (n : ℕ) := OddRunThirdVisitor.Remaining n ∧ ¬Handled n

theorem collatz_iff_remaining :
    (∀ n : ℕ, 0 < n → ∃ i, collatzStep^[i] n=1) ↔
    ∀ n : ℕ, 1 < n → Remaining n → MeetsSmaller n := by
  constructor
  · intro all n nh _; exact mixed_descent_of_collatz all n nh
  · intro rest
    apply OddRunThirdVisitor.collatz_iff_remaining.mpr
    intro n nh old
    by_cases hit : Handled n
    · exact ordinary hit
    · exact rest n nh ⟨old,hit⟩

theorem old_remaining {n : ℕ} (dy : n%131072=73895) (ter : n%2187=21) :
    OddRunThirdVisitor.Remaining n := by
  have h2 : n ≡ 162341031 [MOD 131072] := dy
  have h3 : n ≡ 162341031 [MOD 2187] := ter
  have both : n ≡ 162341031 [MOD 286654464] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 131072 2187)).mp ⟨h2,h3⟩
  have mods (m) (hm : m ∣ 286654464) : n%m=162341031%m := both.of_dvd hm
  have sample : MixedShortcutCandidate 162341031 := by
    unfold MixedShortcutCandidate MixedResidueCandidate HasShortShortcutDescent
    decide +kernel
  obtain ⟨basic,short,rest⟩ := sample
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
    | zero => norm_num at phase en; omega
    | succ r =>
      have shape : 2^(r+1+3)*v=16*(2^r*v) := by rw [show r+1+3=r+4 by omega,pow_add]; ring
      rw [shape] at en
      omega

/-- One eligible cofactor in every block of the same fixed width, for every
prescribed later run. The attained source's initial tower certificate fails. -/
theorem block (r b : ℕ) (hr : 41 ≤ r) :
    ∃ w j t, b < w ∧ w ≤ b+2^104*531441 ∧
      77+2187*j=2^(r+21)*w ∧ 3^r*w=8571+2^104*t ∧
      OddRunThirdVisitor.Remaining (src j) ∧ Handled (src j) := by
  let D : ℕ := 2^104*531441
  obtain ⟨x,hx⟩ := solve_mul ((by decide : Nat.Coprime 3 (2^104)).pow_left r) 8571
  obtain ⟨y,hy⟩ := solve_mul ((by decide : Nat.Coprime 2 531441).pow_left (r+21)) 489965
  let c := Nat.chineseRemainder (by decide : Nat.Coprime (2^104) 531441) x y
  let w := b+1+(c.val+D-(b+1)%D)%D
  have dp : 0 < D := by decide
  have dw := Nat.mod_lt (c.val+D-(b+1)%D) dp
  have bw : b < w := by dsimp only [w]; omega
  have wb : w ≤ b+D := by dsimp only [w]; omega
  have wc : w ≡ c.val [MOD D] := by
    have h := Nat.mod_lt (b+1) dp
    have sum : (b+1)%D+(c.val+D-(b+1)%D)=c.val+D := by clear * - h; omega
    calc
      w ≡ (b+1)%D+(c.val+D-(b+1)%D) [MOD D] :=
        (Nat.mod_modEq (b+1) D).symm.add (Nat.mod_modEq _ D)
      _ ≡ c.val [MOD D] := by rw [sum]; exact Nat.add_mod_right ..
  have w2 : w ≡ x [MOD 2^104] := (wc.of_dvd (by decide +kernel)).trans c.prop.1
  have w3 : w ≡ y [MOD 531441] := (wc.of_dvd (by decide +kernel)).trans c.prop.2
  have ph : (3^r*w)%(2^104)=8571 := (w2.mul_left (3^r)).trans hx
  have rem : (2^(r+21)*w)%531441=489965 := (w3.mul_left (2^(r+21))).trans hy
  let v := (2^(r+21)*w)/531441
  let j := 224+243*v
  have qr := Nat.mod_add_div (2^(r+21)*w) 531441
  have run : 77+2187*j=2^(r+21)*w := by dsimp only [j,v]; omega
  let t := (3^r*w)/(2^104)
  have phase : 3^r*w=8571+2^104*t := by
    have eq := Nat.mod_add_div (3^r*w) (2^104)
    dsimp only [t]; omega
  have pay := DelayedTwentyOneVisitor.paid_of_phase hr (show 0 < w by omega) run phase
  have dy : (src j)%131072=73895 := by
    obtain ⟨_,_,_,_,z,_,_,_,_,lb⟩ := pay
    unfold src
    omega
  have ter : (src j)%2187=21 := by dsimp [src,j]; omega
  exact ⟨w,j,t,bw,wb,run,phase,old_remaining dy ter,⟨j,rfl,pay⟩⟩

/-- For a cofactor below the stated exponential bound, the row-zero source
stays above its start for its full binary horizon despite the smaller merger. -/
theorem live_of_bound {r w j f : ℕ} (wp : 0 < w) (run : 77+2187*j=2^(r+21)*w)
    (small : w < 2^f) (room : 2*f ≤ r+21) : Live (src j) := by
  let h := r+21
  have start : src j < 2^h*w := by dsimp only [src,h]; omega
  have scale := Nat.mul_lt_mul_of_pos_left small (by positivity : 0 < 2^h)
  have upper : src j < 2^(h+f) := by rw [pow_add]; exact start.trans scale
  have cash : 2^f*src j ≤ 3^h*w-1 := by
    have a := Nat.mul_lt_mul_of_pos_left start (by positivity : 0 < 2^f)
    have b := Nat.mul_le_mul_right w (reserve_growth f h room)
    rw [show 2^f*(2^h*w)=2^(h+f)*w by rw [pow_add]; ring] at a
    omega
  have mid := odd_then_reserve (src j) h f w wp (by omega) cash
  have full : drops (src j) (f+h+7) (src j)=false := by
    rw [show drops (src j) (f+h+7) (src j)=drops (src j) (f+h) (76+2187*j) from head_seven j (f+h)]
    rw [show 76+2187*j=2^h*w-1 by dsimp [h]; omega]
    exact mid
  have pos : 0 < src j := by unfold src; omega
  apply (live_iff_drops pos).mpr
  cases eq : drops (src j) ((src j).log2+1) (src j) with
  | false => rfl
  | true =>
    have cap := (Nat.log2_lt pos.ne').mpr upper
    have bad := drops_mono (src j) _ _ (src j) (show (src j).log2+1 ≤ f+h+7 by omega) eq
    simp [full] at bad


/-- The variable-clock mergers really remove unbounded members of the former
mixed residual even when the original full-horizon test sees no forward drop. -/
theorem cofinal_live_removed (N : ℕ) : ∃ j r w t, N < r ∧ N < src j ∧
    77+2187*j=2^(r+21)*w ∧ 3^r*w=8571+2^104*t ∧
    Live (src j) ∧ OddRunThirdVisitor.Remaining (src j) ∧ Handled (src j) ∧ MeetsSmaller (src j) := by
  let r := 3*N+260
  obtain ⟨w,j,t,wp,bound,run,phase,old,hit⟩ := block r 0 (by dsimp [r]; omega)
  have cap : w < 2^124 := by
    have lim : 0+2^104*531441 < 2^124 := by decide +kernel
    exact bound.trans_lt lim
  have live := live_of_bound wp run cap (by dsimp [r]; omega)
  have growth : r+21 < 2^(r+21) := Nat.lt_two_pow_self
  have scale := Nat.le_mul_of_pos_right (2^(r+21)) wp
  exact ⟨j,r,w,t,by dsimp [r]; omega,by clear * - growth scale run; dsimp [src,r] at *; omega,
    run,phase,live,old,hit,ordinary hit⟩

#print axioms cofinal_live_removed

#print axioms clocks
#print axioms ordinary
#print axioms collatz_iff_remaining
#print axioms block
#print axioms live_of_bound
end CollatzConjecture.DelayedMixedSource
