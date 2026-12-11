import Collatz.Community.Ledger.OriginalPowerGapRigidity
import Collatz.Community.Ledger.OriginalSmallClockSeparation
import Collatz.Community.Ledger.OriginalSmallClockTermination
import Collatz.Ledger.PhaseCorrection

/-! # The clock offset of an early meeting of the Forward pair

For the two starts 4u-1 and 64u-1 the difference of heights is four.
A meeting with another clock difference forces a positive low value
on one of the two observed prefixes, settling both trajectories.
-/
namespace CollatzConjecture.OriginalForwardEarlyMeeting

open Function OriginalHighPathDistortion OriginalPowerGapRigidity
open private advance digit step from Collatz.Community.Ledger.OriginalHighPathDistortion
open private unique_powers from Collatz.Community.Ledger.OriginalEarlyPairClockTransfer
open private positive from Collatz.Community.Ledger.OriginalSmallClockTermination
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 320000

abbrev start (h u : ℕ) := 2^h*u-1

private theorem balance {a b u i j : ℕ} (up : 0 < u)
    (hit : T^[i] (start a u)=T^[j] (start b u)) :
    ratio i (start a u)*((2^(i+b)*3^(shortcutOddCount j (start b u)):ℕ):ℚ)=
      ratio j (start b u)*((2^(j+a)*3^(shortcutOddCount i (start a u)):ℕ):ℚ) := by
  have mass (h : ℕ) : (start h u:ℚ)+1=(2:ℚ)^h*u := by
    exact_mod_cast (Nat.sub_add_cancel (by positivity : 0 < (2:ℕ)^h*u))
  unfold ratio
  rw [mass,mass,hit,shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow]
  push_cast
  rw [pow_add,pow_add]
  field_simp

private theorem widen {K a b : ℕ} {x : ℚ} (h : a ≤ b) (g : Loss K a x) : Loss K b x :=
  ⟨g.nonneg,g.upper,g.error.trans (by exact_mod_cast h)⟩

def evenCount (j n : ℕ) := j-shortcutOddCount j n

/-- Only even steps contribute a rounding error. Its denominator is twice
the next shifted state, which stays above twice the observed floor. -/
theorem even_loss {K j n : ℕ} (high : High K j n) : Loss (2*K) (evenCount j n) (ratio j n) := by
  induction j generalizing n with
  | zero =>
    have nz : (n:ℚ)+1≠0 := by positivity
    simp only [evenCount,ratio,shortcutSlope,shortcutOddCount,iterate_zero_apply,pow_zero,
      Nat.cast_one,one_mul,div_self nz,Nat.sub_self]
    exact ⟨by decide,le_rfl,by simp⟩
  | succ j ih =>
    have next : High K j (T n) := fun r le=>by
      simpa only [iterate_succ_apply] using high (r+1) (by omega)
    have seen : K ≤ T n+1 := by simpa only [iterate_one,Function.comp_apply] using high 1 (by omega)
    have bound:=shortcutOddCount_le j (T n)
    rw [advance]
    by_cases parity : Even n
    · have one : Loss (2*K) 1 (perStep n) := digit (by omega) (Nat.mul_le_mul_left 2 seen)
        (step n).1 (step n).2
      have time : evenCount (j+1) n=1+evenCount j (T n) := by
        unfold evenCount;rw [shortcutOddCount,ite_eq_left parity];omega
      rw [time];exact one.mul (ih next)
    · have odd : n%2=1 := by have:=Nat.mod_lt n (by decide : 0<2);rw [Nat.even_iff] at parity;omega
      have size : 3*(n+1)=2*((3*n+1)/2+1) := by omega
      have isOne : perStep n=1 := by
        unfold perStep factor shortcutStep
        rw [ite_eq_right parity,ite_eq_right parity,size,div_self];positivity
      have time : evenCount (j+1) n=evenCount j (T n) := by
        unfold evenCount;rw [shortcutOddCount,ite_eq_right parity];omega
      rw [isOne,one_mul,time];exact ih next

/-- The bound 256 controls only the difference of the adjusted binary
exponents. The two absolute clocks and the two heights may be larger. -/
theorem tower_clocks {a b u i j K : ℕ} (up : 0 < u)
    (leftGap : j+a-(i+b) ≤ 256) (rightGap : i+b-(j+a) ≤ 256)
    (room : max (evenCount i (start a u)) (evenCount j (start b u))*480 < 2*K) (left : High K i (start a u)) (right : High K j (start b u))
    (hit : T^[i] (start a u)=T^[j] (start b u)) :
    j+a=i+b ∧ shortcutOddCount i (start a u)=shortcutOddCount j (start b u) := by
  let P:=j+a
  let Q:=i+b
  let d:=min P Q
  let p:=P-d
  let q:=Q-d
  let g:=shortcutOddCount i (start a u)
  let h:=shortcutOddCount j (start b u)
  let x:=2^p*3^g
  let y:=2^q*3^h
  have ep : d+p=P := by dsimp only [p,d];omega
  have eq : d+q=Q := by dsimp only [q,d];omega
  have psmall : p ≤ 256 := by dsimp only [p,d,P,Q];omega
  have qsmall : q ≤ 256 := by dsimp only [q,d,P,Q];omega
  have apart : Away 480 x y := products (H:=256) (by decide) (fun _ le _=>
    OriginalSmallClockSeparation.power_gap_128 le) psmall qsmall
  have bx : 2^P*3^g=2^d*x := by rw [←ep,pow_add];dsimp only [x];ring
  have byval : 2^Q*3^h=2^d*y := by rw [←eq,pow_add];dsimp only [y];ring
  have combined:=balance up hit
  change ratio i (start a u)*((2^Q*3^h:ℕ):ℚ)=ratio j (start b u)*((2^P*3^g:ℕ):ℚ) at combined
  rw [bx,byval] at combined
  push_cast at combined
  have normalized : ratio i (start a u)*(y:ℚ)=ratio j (start b u)*(x:ℚ) := by
    apply mul_left_cancel₀ (by positivity : (2:ℚ)^d≠0)
    calc (2:ℚ)^d*(ratio i (start a u)*y) = ratio i (start a u)*((2:ℚ)^d*y) := by ring
         _ = ratio j (start b u)*((2:ℚ)^d*x) := combined
         _ = _ := by ring
  have same : x=y := separation (by decide : 0 < 480) (by dsimp only [x];positivity)
    (by dsimp only [y];positivity) room (widen (le_max_left ..) (even_loss left))
    (widen (le_max_right ..) (even_loss right)) apart normalized
  obtain ⟨twos,threes⟩:=unique_powers same
  exact ⟨by change P=Q;omega,threes⟩

def Visit (bound n j : ℕ) := ∃ t ≤ j, 0<T^[t] n ∧ T^[t] n<bound

private theorem visited {K n j : ℕ} (np : 0 < n) (h : ¬High (K+1) j n) : Visit K n j := by
  unfold High at h
  push Not at h
  obtain ⟨t,le,low⟩:=h
  exact ⟨t,le,positive np _,by omega⟩

private theorem iterate_settled (t n : ℕ) : ShortcutReachesOne (T^[t] n) ↔ ShortcutReachesOne n := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply',shortcutReachesOne_step_iff];exact ih

private theorem settled {x y i j K : ℕ} (hit : T^[i] x=T^[j] y) (small : K ≤ 123841)
    (visit : Visit K x i ∨ Visit K y j) : ShortcutReachesOne x ∧ ShortcutReachesOne y := by
  have equiv : ShortcutReachesOne x ↔ ShortcutReachesOne y := by
    rw [←iterate_settled i x,←iterate_settled j y,hit]
  have done {n k : ℕ} (v : Visit K n k) : ShortcutReachesOne n := by
    obtain ⟨t,_,zp,low⟩:=v
    exact (iterate_settled t n).mp (OriginalSmallClockTermination.reaches_one zp (low.trans_le small))
  exact visit.elim (fun l=>⟨done l,equiv.mp (done l)⟩) (fun r=>⟨equiv.mpr (done r),done r⟩)

def dose (u i j : ℕ) := max (evenCount i (4*u-1)) (evenCount j (64*u-1))*240

theorem dose_le (u i j : ℕ) : dose u i j ≤ max i j*240 :=
  Nat.mul_le_mul_right _ (max_le ((Nat.sub_le ..).trans (le_max_left ..))
    ((Nat.sub_le ..).trans (le_max_right ..)))

/-- For every meeting on clocks through 128, either the upper arm has
four more steps and exactly the same odd count, or both starts reach
one and a visit below the stated clock-dependent bound is witnessed. -/
theorem forward_128 {u i j : ℕ} (up : 0 < u) (ie : i ≤ 128) (je : j ≤ 128)
    (hit : T^[i] (4*u-1)=T^[j] (64*u-1)) :
    (j=i+4 ∧ shortcutOddCount i (4*u-1)=shortcutOddCount j (64*u-1)) ∨
    (Visit (dose u i j) (4*u-1) i ∨ Visit (dose u i j) (64*u-1) j) ∧
      ShortcutReachesOne (4*u-1) ∧ ShortcutReachesOne (64*u-1) := by
  let K:=dose u i j
  have cap : K ≤ 123841 := (dose_le ..).trans (by omega)
  have room : max (evenCount i (start 2 u)) (evenCount j (start 6 u))*480 < 2*(K+1) := by
    dsimp only [K,dose];change max (evenCount i (4*u-1)) (evenCount j (64*u-1))*480 < _;omega
  by_cases left : High (K+1) i (start 2 u)
  · by_cases right : High (K+1) j (start 6 u)
    · obtain ⟨clocks,odds⟩:=tower_clocks (a:=2) (b:=6) up (by omega) (by omega)
        room left right hit
      exact Or.inl ⟨by omega,odds⟩
    · have visit : Visit K (4*u-1) i ∨ Visit K (64*u-1) j :=
        .inr (visited (by omega) right)
      exact Or.inr ⟨visit,settled hit cap visit⟩
  · have visit : Visit K (4*u-1) i ∨ Visit K (64*u-1) j :=
      .inl (visited (by omega) left)
    exact Or.inr ⟨visit,settled hit cap visit⟩

/-- The project's unmerged condition for the two physical starts. -/
def Unmerged (u : ℕ) := ∀ t : ℕ, T^[t+2] (4*u-1) ≠ T^[t+6] (64*u-1)

theorem exceptional_128 {u i j : ℕ} (up : 0 < u) (unmerged : Unmerged u)
    (ie : i ≤ 128) (je : j ≤ 128) (hit : T^[i] (4*u-1)=T^[j] (64*u-1)) :
    (Visit (dose u i j) (4*u-1) i ∨ Visit (dose u i j) (64*u-1) j) ∧
      ShortcutReachesOne (4*u-1) ∧ ShortcutReachesOne (64*u-1) := by
  rcases forward_128 up ie je hit with exactTime|paid
  · obtain ⟨rfl,_⟩:=exactTime
    apply False.elim (unmerged i _)
    rw [Nat.add_comm i 2,show i+6=2+(i+4) by omega,iterate_add_apply,iterate_add_apply,hit]
  · exact paid

#print axioms tower_clocks
#print axioms forward_128
#print axioms exceptional_128
end CollatzConjecture.OriginalForwardEarlyMeeting
