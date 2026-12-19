import Collatz.Community.Ledger.Row314Ray29FiveSection

namespace CollatzConjecture.Row314Ray29Level25Section

open Function
open Row314Ray29Ordinary (ray29)

private abbrev A : ℕ := 905218955144
private abbrev M : ℕ := 3^25

/-- The physical 25-step head on the exact progression of the level-25 test. -/
theorem head (k : ℕ) :
    shortcutStep^[25] (ray29 (9+50*k)) = 5*(905218955144+3^25*(5*k)) := by
  simpa only [show 9+10*(5*k)=9+50*k by omega] using Row314Ray29FiveSection.head (5*k)

/-- The four residue classes of 14 times the powers of 2 modulo 15. -/
private def compatible (w : ℕ) : Prop := w%15=7 ∨ w%15=11 ∨ w%15=13 ∨ w%15=14

private structure Entry where
  clock : ℕ
  base : ℕ
  slope : ℕ
  lift : ℕ

/-- The columns describe w=base+slope*j and the argument 2^clock*lift*j
in the affine iteration formula for 5w. -/
private def entry : ℕ → Entry
  | 0 => ⟨7, 14233758408937, 211344603217920, 8255648563200⟩
  | 1 => ⟨10, 544501020903697, 5072270477230080, 24766945689600⟩
  | 2 => ⟨12, 332174151107953, 2254342434324480, 2751882854400⟩
  | 3 => ⟨7, 13198370265029, 70448201072640, 2751882854400⟩
  | 4 => ⟨5, 12012223730951, 52836150804480, 8255648563200⟩
  | 5 => ⟨12, 602695243226893, 2254342434324480, 2751882854400⟩
  | 6 => ⟨2, 6089668423241, 19813556551680, 24766945689600⟩
  | 7 => ⟨4, 27528842741233, 79254226206720, 24766945689600⟩
  | 8 => ⟨13, 582144223563881, 1502894956216320, 917294284800⟩
  | 9 => ⟨11, 481695016359401, 1127171217162240, 2751882854400⟩
  | 10 => ⟨9, 131695466261473, 281792804290560, 2751882854400⟩
  | 11 => ⟨12, 381245809154921, 751447478108160, 917294284800⟩
  | 12 => ⟨4, 43379687982577, 79254226206720, 24766945689600⟩
  | 13 => ⟨10, 331021205552681, 563585608581120, 2751882854400⟩
  | 14 => ⟨0, 9322504889834, 14860167413760, 74300837068800⟩
  | 15 => ⟨8, 282081040679377, 422689206435840, 8255648563200⟩
  | 16 => ⟨9, 66441913097069, 93930934763520, 917294284800⟩
  | 17 => ⟨6, 78974044298561, 105672301608960, 8255648563200⟩
  | 18 => ⟨10, 147912775756301, 187861869527040, 917294284800⟩
  | 19 => ⟨0, 12294538372586, 14860167413760, 74300837068800⟩
  | 20 => ⟨7, 183309440983273, 211344603217920, 8255648563200⟩
  | 21 => ⟨2, 17977802354249, 19813556551680, 24766945689600⟩
  | 22 => ⟨8, 1201302055444241, 1268067619307520, 24766945689600⟩
  | 23 => ⟨7, 69556931123141, 70448201072640, 2751882854400⟩
  | 24 => ⟨13, 13895972959880977, 13526054605946880, 8255648563200⟩
  | _ => ⟨0,0,0,0⟩

private def Checked (r : ℕ) : Prop :=
  let a := entry r
  a.clock ≤ 13 ∧ compatible a.base ∧ a.slope%15=0 ∧
  5*a.slope=2^a.clock*a.lift ∧
  shortcutStep^[a.clock] (5*a.base)=ray29 r ∧
  shortcutSlope a.clock (5*a.base)*a.lift=25*2972033482752

private theorem checked (r : Fin 25) : Checked r := by
  have table : ∀ i : Fin 25, Checked i := by unfold Checked compatible; decide +kernel
  exact table r

private theorem add_slope (x d j : ℕ) (hx : compatible x) (hd : d%15=0) :
    compatible (x+d*j) := by
  unfold compatible at *
  simpa only [Nat.add_mod _ _ 15, Nat.mul_mod d j 15, hd,zero_mul,
      Nat.zero_mod, Nat.add_zero, Nat.mod_mod] using hx

private theorem ancestor (t : ℕ) : ∃ w h : ℕ, compatible w ∧ h ≤ 13 ∧
    shortcutStep^[h] (5*w)=ray29 t := by
  let r := t%25
  let j := t/25
  have hj : t = r+25*j := by dsimp [r,j]; omega
  have hr : r<25 := Nat.mod_lt _ (by decide)
  let a := entry r
  obtain ⟨hc,hu,hs,hl,hb,hg⟩ := checked ⟨r,hr⟩
  change a.clock ≤ 13 at hc
  change compatible a.base at hu
  change a.slope%15=0 at hs
  change 5*a.slope=2^a.clock*a.lift at hl
  change shortcutStep^[a.clock] (5*a.base)=ray29 r at hb
  change shortcutSlope a.clock (5*a.base)*a.lift=25*2972033482752 at hg
  refine ⟨a.base+a.slope*j,a.clock,add_slope _ _ _ hu hs,hc,?_⟩
  rw [show 5*(a.base+a.slope*j) = 5*a.base+2^a.clock*(a.lift*j) by
          rw [← Nat.mul_assoc,←hl]; ring,shortcutIterate_add_pow,hb,← Nat.mul_assoc,hg,hj]
  unfold ray29
  ring

/-- A compatible ancestor of each lower buyer is at most 13 literal steps away. -/
theorem ancestor13 (t : ℕ) : ∃ w h : ℕ,
    (w%15=7 ∨ w%15=11 ∨ w%15=13 ∨ w%15=14) ∧ h ≤ 13 ∧
    shortcutStep^[h] (5*w)=ray29 t := ancestor t

private theorem doubleCompatible (x : ℕ) (hc : compatible x) : compatible (2*x) := by
  unfold compatible at *
  omega

private theorem scaleCompatible (s w : ℕ) (hc : compatible w) : compatible (2^s*w) := by
  induction s with
  | zero => simpa using hc
  | succ s ih =>
    rw [pow_succ,show 2^s*2*w=2*(2^s*w) by ring]
    exact doubleCompatible _ ih

private theorem ternaryUnit {x : ℕ} (hc : compatible x) : x%3 ≠ 0 := by
  unfold compatible at hc
  omega

private theorem oneOrFour (x : ℕ) (hc : compatible x) (ht : x%3=2) :
    x%5=4 ∨ x%5=1 := by
  unfold compatible at hc
  omega

private theorem modThree (u : ℕ) : (905218955144+3*u)%3=2 := by omega

private theorem possibilities (k : ℕ) (hc : compatible (A+M*k)) :
    (A+M*k)%5=4 ∨ (A+M*k)%5=1 := by
  apply oneOrFour _ hc
  rw [show A+M*k = 905218955144+3*(282429536481*k) by
    change 905218955144+847288609443*k = _
    ring]
  exact modThree _

private theorem fiveCancel (k l : ℕ) (h : (4+3*k+5*l)%5=4) : 5 ∣ k := by omega

private theorem fiveIndex (k : ℕ) (hk : (A+M*k)%5=4) : 5 ∣ k := by
  have eq : A+M*k = 4+3*k+5*(181043791028+169457721888*k) := by
    change 905218955144+847288609443*k = _
    ring
  exact fiveCancel _ _ (eq ▸ hk)

private theorem fourTwo (k : ℕ) : 2^(4*k+2) ≡ 4 [MOD 5] := by
  have base : 2^4 ≡ 1 [MOD 5] := by decide
  rw [pow_add,pow_mul,show (2:ℕ)^2=4 by decide]
  simpa only [one_pow,one_mul] using (base.pow k).mul_right 4

private theorem flip : (2:ℕ)^(2*3^24) ≡ 4 [MOD 5] := by
  rw [show (2:ℕ)*3^24=4*141214768240+2 by decide]
  exact fourTwo _

private theorem shiftGiven (a m k z v : ℕ)
    (hz : z=1+m*(1+3*v)) (hp : z ≡ 4 [MOD 5]) (hk : (a+m*k)%5=1) :
    ∃ n, k ≤ n ∧ a+m*n = z*(a+m*k) ∧ (a+m*n)%5=4 := by
  let n := k+(1+3*v)*(a+m*k)
  have hn : a+m*n = z*(a+m*k) := by dsimp only [n]; rw [hz]; ring
  have hx : (a+m*k) ≡ 1 [MOD 5] := hk
  exact ⟨n,Nat.le_add_right _ _,hn,hn ▸ hp.mul hx⟩

private theorem genericShift (a k i : ℕ) (hf : 2^(2*3^i) ≡ 4 [MOD 5])
    (hk : (a+3^(i+1)*k)%5=1) :
    ∃ n, k ≤ n ∧ a+3^(i+1)*n=2^(2*3^i)*(a+3^(i+1)*k) ∧ (a+3^(i+1)*n)%5=4 := by
  obtain ⟨v,hv⟩ := Row314FourPortComponent.TernaryLog.period_form i
  exact shiftGiven a (3^(i+1)) k (2^(2*3^i)) v hv hf hk

private theorem genericPlace (a i w R : ℕ) (hc : compatible w) (ha : a%3 ≠ 0)
    (hf : 2^(2*3^i) ≡ 4 [MOD 5])
    (choices : ∀ j, compatible (a+3^(i+1)*j) →
      (a+3^(i+1)*j)%5=4 ∨ (a+3^(i+1)*j)%5=1)
    (index : ∀ j, (a+3^(i+1)*j)%5=4 → 5 ∣ j) :
    ∃ s k, R<k ∧ a+3^(i+1)*(5*k) = 2^s*w := by
  obtain ⟨s,k,hk,he⟩ := Row314FourPortComponent.place a w (i+1) (5*R) ha (ternaryUnit hc)
  have good : compatible (a+3^(i+1)*k) := he ▸ scaleCompatible s w hc
  have finish (e j : ℕ) (hj : 5*R<j) (hm : (a+3^(i+1)*j)%5=4) (eq : a+3^(i+1)*j=2^e*w) :
      ∃ e' k', R<k' ∧ a+3^(i+1)*(5*k')=2^e'*w := by
    obtain ⟨k',hj'⟩ := index j hm
    exact ⟨e,k',(by omega),hj' ▸ eq⟩
  rcases choices k good with ok | changePhase
  · exact finish s k hk ok he
  · obtain ⟨j,hj,shift,ok⟩ := genericShift a k i hf changePhase
    apply finish (2*3^i+s) j (lt_of_lt_of_le hk hj) ok
    rw [shift,he,pow_add,Nat.mul_assoc]

private theorem place (w R : ℕ) (hc : compatible w) :
    ∃ s k, R<k ∧ A+M*(5*k)=2^s*w := by
  exact genericPlace A 24 w R hc (by decide) flip possibilities fiveIndex

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (h n : ℕ) :
    P n ↔ P (shortcutStep^[h] n) := by
  induction h generalizing n with
  | zero => exact Iff.rfl
  | succ h ih => rw [Function.iterate_succ_apply]; exact (inv n).trans (ih _)

private theorem halve (s y : ℕ) : shortcutStep^[s] (2^s*y) = y := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply, pow_succ,
      show 2^s * 2 * y = 2 * (2^s * y) by ring]
    simpa [shortcutStep, even_two_mul] using ih

/-- Every old lower buyer is reached by an arbitrarily late buyer of the single
progression used for the actual level-25 coefficient pair. -/
theorem represents (t R : ℕ) : ∃ k m, R<k ∧
    shortcutStep^[m] (ray29 (9+50*k))=ray29 t := by
  obtain ⟨w,h,hc,_,hw⟩ := ancestor t
  obtain ⟨s,k,hk,he⟩ := place w R hc
  have meet : shortcutStep^[25] (ray29 (9+50*k))=2^s*(5*w) := by
    rw [head k,he]; ring
  exact ⟨k,h+(s+25),hk,by
    rw [Function.iterate_add_apply,Function.iterate_add_apply,meet,halve,hw]⟩

theorem labels (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) (R : ℕ) :
    (∀ k, R<k → P (ray29 (9+50*k))) ↔ ∀ n, 0<n → P n := by
  rw [←Row314Ray29Ordinary.ray29_iff P inv]
  constructor
  · intro all t
    obtain ⟨k,m,hk,he⟩ := represents t R
    have p := (along inv m _).mp (all k hk)
    rwa [he] at p
  · intro all k _
    exact all _

theorem goals (R : ℕ) : Row314RayFirstFailureCriteria.Goals ↔
    ∀ k, R<k → ReachesOne (ray29 (9+50*k)) :=
  Row314RayFirstFailureCriteria.goals_iff.trans
    (labels ReachesOne OneFamilyChainEndToEnd.reachesOne_shortcut_invariant R).symm

end CollatzConjecture.Row314Ray29Level25Section
