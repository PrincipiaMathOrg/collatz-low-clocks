import Collatz.Community.Ledger.SteepRowPaper
import Collatz.Community.Ledger.PeriodThreeSparseSources

/-! A self-contained return from the maximum-slope paper request to its smaller sibling. -/
namespace CollatzConjecture.SteepSameSourceReturn
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open SteepRowPaper (steepFirst steepSecond)
open private lapFive lapSeven repeat_laps exitFive exitSeven canonicalLoBefore canonicalHiBefore
  from Collatz.Community.Ledger.ExpandingPeriodThreeMeetings

abbrev C (t : ℕ) := parent steepFirst t
abbrev B (t : ℕ) := parent steepSecond t
abbrev N (t : ℕ) := source steepSecond t
def Y (t : ℕ) := 13476627791+10460353203*t

private theorem affine (k b a A D t : ℕ)
    (factor : a=2^k*(a/2^k)) (slope : shortcutSlope k b*(a/2^k)=A)
    (last : shortcutStep^[k] b=D) :
    shortcutStep^[k] (b+a*t)=D+A*t := by
  have start : b+a*t=b+2^k*((a/2^k)*t) := by
    calc b+a*t = b+(2^k*(a/2^k))*t := congrArg (fun z => b+z*t) factor
         _ = _ := by ring
  rw [start,shortcutIterate_add_pow,last,←Nat.mul_assoc,slope]

set_option maxRecDepth 10000
theorem cores (t : ℕ) :
    shortcutStep^[21] (C t)=9*Y t-1 ∧ shortcutStep^[32] (B t)=Y t ∧
    shortcutStep^[21] (9*C t-1)=shortcutStep^[32] (9*B t-1) := by
  change shortcutStep^[21] (478628544394+371504185344*t)=9*Y t-1 ∧
    shortcutStep^[32] (326743752981898+253613523861504*t)=Y t ∧
    shortcutStep^[21] (9*(478628544394+371504185344*t)-1)=
      shortcutStep^[32] (9*(326743752981898+253613523861504*t)-1)
  unfold Y
  rw [show 9*(478628544394+371504185344*t)-1=4307656899545+3343537668096*t by omega,
      show 9*(326743752981898+253613523861504*t)-1=2940693776837081+2282521714753536*t by omega]
  rw [affine 21 478628544394 371504185344 94143178827 121289650118 t (by decide) (by decide +kernel) (by decide +kernel),
      affine 32 326743752981898 253613523861504 10460353203 13476627791 t (by decide) (by decide +kernel) (by decide +kernel),
      affine 21 4307656899545 3343537668096 31381059609 40429883366 t (by decide) (by decide +kernel) (by decide +kernel),
      affine 32 2940693776837081 2282521714753536 31381059609 40429883366 t (by decide) (by decide +kernel) (by decide +kernel)]
  omega

theorem smaller_paid {P : ℕ → Prop} (t : ℕ) (live : drops (N t) (N t).size (N t)=false)
    (below : TriplingAgreementBelowWith (rank Nat.size paperRequests 196609) P (B t)) :
    S (C t) ∧ S (B t) ∧ C t < B t ∧ B t < 9*196609*C t ∧ Q P (C t) := by
  have c : S (C t) := sparse_of_request SteepRowPaper.steepFirst_mem (by decide)
    (by change (478628544394+371504185344*t)%144=10;omega) live
  have b : S (B t) := sparse_of_request SteepRowPaper.steepSecond_mem (by decide)
    (by change (326743752981898+253613523861504*t)%144=10;omega) live
  have lt : C t < B t := by change 478628544394+371504185344*t < 326743752981898+253613523861504*t;omega
  have pricey : B t < 9*196609*C t := by
    change 326743752981898+253613523861504*t < 9*196609*(478628544394+371504185344*t)
    omega
  exact ⟨c,b,lt,pricey,below _ (by change 0<478628544394+371504185344*t;omega)
    (by change (478628544394+371504185344*t)%9=1;omega)
    (by rw [rank_at_sparse c,rank_at_sparse b];exact lt)⟩

/-- Exact on the whole live steep ray at its own caller. The surrogate Y need
not itself be an admissible gate. -/
theorem surrogate {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ)
    (live : drops (N t) (N t).size (N t)=false)
    (below : TriplingAgreementBelowWith (rank Nat.size paperRequests 196609) P (B t)) :
    Q P (B t) ↔ Q P (Y t) := by
  obtain ⟨cl,bl,up⟩ := cores t
  have c := (smaller_paid t live below).2.2.2.2
  have l := TriplingR3NativeAdapter.labels hp 21 (C t)
  have r := TriplingR3NativeAdapter.labels hp 32 (B t)
  have x := TriplingR3NativeAdapter.labels hp 21 (9*C t-1)
  have y := TriplingR3NativeAdapter.labels hp 32 (9*B t-1)
  rw [cl] at l
  rw [bl] at r
  rw [up] at x
  change (P (B t) ↔ P (9*B t-1)) ↔ (P (Y t) ↔ P (9*Y t-1))
  exact iff_congr r (y.trans (x.symm.trans (c.symm.trans l)))

private theorem enter (m u y : ℕ) (form : y+20=2048*(8^m*u)) (pos : 0<u) :
    shortcutStep^[11] y=729*(8^m*u)-5 ∧
    shortcutStep^[11] (9*y-1)=729*(8^m*u)-7 := by
  let z := 8^m*u
  have zp : 0<z := by dsimp [z];positivity
  change y+20=2048*z at form
  change shortcutStep^[11] y=729*z-5 ∧ shortcutStep^[11] (9*y-1)=729*z-7
  have a : y=2028+2^11*(1*(z-1)) := by norm_num;omega
  have b : 9*y-1=18251+2^11*(9*(z-1)) := by norm_num;omega
  rw [a,shortcutIterate_add_pow,show shortcutStep^[11] 2028=724 by decide,
    show shortcutSlope 11 2028=729 by decide]
  rw [a] at b
  rw [b,shortcutIterate_add_pow,show shortcutStep^[11] 18251=722 by decide,
    show shortcutSlope 11 18251=81 by decide]
  omega

private theorem finalLaps (m u y : ℕ) (form : y+20=2048*(8^m*u)) (pos : 0<u) :
    shortcutStep^[3*m+11] y=729*9^m*u-5 ∧
    shortcutStep^[3*m+11] (9*y-1)=729*9^m*u-7 := by
  obtain ⟨lo,hi⟩ := enter m u y form pos
  have big : 2 ≤ 729*u := by omega
  rw [iterate_add_apply,iterate_add_apply,lo,hi,show 729*(8^m*u)=8^m*(729*u) by ring,
    repeat_laps lapFive m _ big,repeat_laps lapSeven m _ big,
    show 9^m*(729*u)=729*9^m*u by ring]
  exact ⟨rfl,rfl⟩

/-- The two lower arms first agree at the displayed eleven-step clock offset. -/
theorem pair_return (m u t : ℕ) (pos : 0<u) (form : Y t+20=2048*(8^m*u))
    (phase : (729*9^m*u)%16=15) :
    shortcutStep^[47+3*m] (B t)=shortcutStep^[36+3*m] (C t) ∧
    (∀ j<36+3*m, shortcutStep^[j+11] (B t)≠shortcutStep^[j] (C t)) ∧
    shortcutStep^[32] (9*B t-1)=shortcutStep^[21] (9*C t-1) := by
  obtain ⟨c,b,up⟩ := cores t
  obtain ⟨x,y⟩ := finalLaps m u (Y t) form pos
  let h := (729*9^m*u)/16
  have a : 729*9^m*u-5=16*h+10 := by dsimp [h];omega
  have e : 729*9^m*u-7=16*h+8 := by dsimp [h];omega
  have atClock (i : ℕ) :
      shortcutStep^[i+(3*m+11)+32] (B t)=shortcutStep^[i] (16*h+10) ∧
      shortcutStep^[i+(3*m+11)+21] (C t)=shortcutStep^[i] (16*h+8) := by
    constructor
    · rw [iterate_add_apply,b,iterate_add_apply,x,a]
    · rw [iterate_add_apply,c,iterate_add_apply,y,e]
  have last := atClock 4
  rw [exitFive h (by omega),exitSeven h (by omega)] at last
  have pen := atClock 3
  rw [canonicalLoBefore,canonicalHiBefore] at pen
  refine ⟨?_,?_,up.symm⟩
  · rw [show 47+3*m=4+(3*m+11)+32 by omega, show 36+3*m=4+(3*m+11)+21 by omega]
    exact last.1.trans last.2.symm
  · intro j early eqn
    have lim : j ≤ 35+3*m := by omega
    let d := 35+3*m-j
    have later := congrArg (fun z => shortcutStep^[d] z) eqn
    change shortcutStep^[d] (shortcutStep^[j+11] (B t)) =
      shortcutStep^[d] (shortcutStep^[j] (C t)) at later
    rw [←iterate_add_apply,←iterate_add_apply,
      show d+(j+11)=3+(3*m+11)+32 by dsimp [d];omega,
      show d+j=3+(3*m+11)+21 by dsimp [d];omega,pen.1,pen.2] at later
    omega

theorem paid_return {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (m u t : ℕ)
    (pos : 0<u) (form : Y t+20=2048*(8^m*u)) (phase : (729*9^m*u)%16=15)
    (live : drops (N t) (N t).size (N t)=false)
    (below : TriplingAgreementBelowWith (rank Nat.size paperRequests 196609) P (B t)) :
    Q P (B t) := by
  obtain ⟨lo,_,hi⟩ := pair_return m u t pos form phase
  have buy := (smaller_paid t live below).2.2.2.2
  have l := TriplingR3NativeAdapter.labels hp (47+3*m) (B t)
  have lc := TriplingR3NativeAdapter.labels hp (36+3*m) (C t)
  have r := TriplingR3NativeAdapter.labels hp 32 (9*B t-1)
  have rc := TriplingR3NativeAdapter.labels hp 21 (9*C t-1)
  rw [lo] at l
  rw [hi] at r
  exact l.trans (lc.symm.trans (buy.trans (rc.trans r.symm)))

end CollatzConjecture.SteepSameSourceReturn
