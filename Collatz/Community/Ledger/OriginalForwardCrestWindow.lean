import Collatz.Community.Ledger.OriginalForwardEarlyMeeting
import Collatz.Ledger.SignedFiveAdaptive

/-! # The unmerged Forward pair after a tower of arbitrary height

Shifting both starts to their tower tops replaces their initial ratio by
the exact factor 81. The bound for a low visit then uses only the steps
after the tops. The common height does not consume the clock allowance.
-/
namespace CollatzConjecture.OriginalForwardCrestWindow

open Function OriginalHighPathDistortion OriginalPowerGapRigidity OriginalForwardEarlyMeeting
open private unique_powers from Collatz.Community.Ledger.OriginalEarlyPairClockTransfer
open private widen visited settled iterate_settled from Collatz.Community.Ledger.OriginalForwardEarlyMeeting
open private signedFive_adaptive_odd_run from Collatz.Ledger.SignedFiveAdaptive
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 260000

def floorBound (x y i j : ℕ) := max (evenCount i x) (evenCount j y)*240

theorem floorBound_le (x y i j : ℕ) : floorBound x y i j ≤ max i j*240 :=
  Nat.mul_le_mul_right _ (max_le ((Nat.sub_le ..).trans (le_max_left ..))
    ((Nat.sub_le ..).trans (le_max_right ..)))

private theorem balance {v g i j : ℕ} (vp : 0 < v)
    (hit : T^[i] (v-1)=T^[j] (3^g*v-1)) :
    ratio i (v-1)*((2^i*3^(shortcutOddCount j (3^g*v-1)+g):ℕ):ℚ)=
      ratio j (3^g*v-1)*((2^j*3^(shortcutOddCount i (v-1)):ℕ):ℚ) := by
  have low : ((v-1:ℕ):ℚ)+1=v := by exact_mod_cast Nat.sub_add_cancel vp
  have high : ((3^g*v-1:ℕ):ℚ)+1=(3:ℚ)^g*v := by
    exact_mod_cast (Nat.sub_add_cancel (by positivity : 0<(3:ℕ)^g*v))
  unfold ratio
  rw [low,high,hit,shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow]
  push_cast
  rw [pow_add]
  field_simp

/-- A common power of three can be absorbed into v; the difference g
in the two starting exponents is unrestricted. -/
theorem ternary_clocks {v g i j K : ℕ} (vp : 0 < v) (ie : i ≤ 256) (je : j ≤ 256)
    (room : floorBound (v-1) (3^g*v-1) i j < K) (left : High K i (v-1))
    (right : High K j (3^g*v-1)) (hit : T^[i] (v-1)=T^[j] (3^g*v-1)) :
    i=j ∧ shortcutOddCount i (v-1)=shortcutOddCount j (3^g*v-1)+g := by
  let p:=shortcutOddCount i (v-1)
  let q:=shortcutOddCount j (3^g*v-1)+g
  have apart : Away 480 (2^j*3^p) (2^i*3^q) := products (H:=256) (by decide)
    (fun _ small _=>OriginalSmallClockSeparation.power_gap_128 small) je ie
  have wide : max (evenCount i (v-1)) (evenCount j (3^g*v-1))*480 < 2*K := by
    unfold floorBound at room;omega
  have same : 2^j*3^p=2^i*3^q := separation (by decide : 0 < 480) (by positivity)
    (by positivity) wide (widen (le_max_left ..) (even_loss left))
    (widen (le_max_right ..) (even_loss right)) apart (balance vp hit)
  obtain ⟨clocks,counts⟩:=unique_powers same
  exact ⟨clocks.symm,counts⟩

theorem ternary_256 {v g i j : ℕ} (vp : 1 < v) (ie : i ≤ 256) (je : j ≤ 256)
    (hit : T^[i] (v-1)=T^[j] (3^g*v-1)) :
    let l:=v-1
    let r:=3^g*v-1
    let K:=floorBound l r i j
    (i=j ∧ shortcutOddCount i l=shortcutOddCount j r+g) ∨
    (Visit K l i ∨ Visit K r j) ∧ ShortcutReachesOne l ∧ ShortcutReachesOne r := by
  let l:=v-1
  let r:=3^g*v-1
  let K:=floorBound l r i j
  have lp : 0<l := by dsimp only [l];omega
  have rp : 0<r := by
    have h:=Nat.le_mul_of_pos_left v (by positivity : 0<(3:ℕ)^g)
    dsimp only [r];omega
  have cap : K ≤ 123841 := (floorBound_le ..).trans (by omega)
  by_cases left : High (K+1) i l
  · by_cases right : High (K+1) j r
    · exact Or.inl (ternary_clocks (by omega) ie je (Nat.lt_succ_self K) left right hit)
    · have v : Visit K l i ∨ Visit K r j := .inr (visited rp right)
      exact Or.inr ⟨v,settled hit cap v⟩
  · have v : Visit K l i ∨ Visit K r j := .inl (visited lp left)
    exact Or.inr ⟨v,settled hit cap v⟩

/-- With u=2^h w, an unmerged pair meeting within 256 steps of the
respective crests contains a low state on one of the post-crest paths.
Both physical starts terminate. This holds for every h. -/
theorem exceptional_crests {h w i j : ℕ} (wp : 0 < w) (e : Unmerged (2^h*w))
    (ie : i ≤ 256) (je : j ≤ 256)
    (hit : T^[i] (3^(h+2)*w-1)=T^[j] (3^(h+6)*w-1)) :
    let x:=3^(h+2)*w-1
    let y:=3^(h+6)*w-1
    let K:=floorBound x y i j
    (Visit K x i ∨ Visit K y j) ∧
      ShortcutReachesOne (4*(2^h*w)-1) ∧ ShortcutReachesOne (64*(2^h*w)-1) := by
  have low : T^[h+2] (4*(2^h*w)-1)=3^(h+2)*w-1 := by
    rw [show 4*(2^h*w)=2^(h+2)*w by rw [pow_add];ring]
    exact signedFive_adaptive_odd_run _ _ wp
  have high : T^[h+6] (64*(2^h*w)-1)=3^(h+6)*w-1 := by
    rw [show 64*(2^h*w)=2^(h+6)*w by rw [pow_add];ring]
    exact signedFive_adaptive_odd_run _ _ wp
  have scale : 3^4*(3^(h+2)*w)=3^(h+6)*w := by
    rw [←Nat.mul_assoc,←pow_add,show 4+(h+2)=h+6 by omega]
  have vp : 1 < 3^(h+2)*w := (show 1 < 3^(h+2) from
    Nat.one_lt_pow (by omega) (by decide)).trans_le (Nat.le_mul_of_pos_right _ wp)
  have cases:=ternary_256 (v:=3^(h+2)*w) (g:=4) vp ie je (by rw [scale];exact hit)
  dsimp only at cases
  rw [scale] at cases
  rcases cases with ⟨rfl,_⟩|⟨paid,left,right⟩
  · exfalso
    apply e (i+h)
    rw [Nat.add_assoc,Nat.add_assoc,iterate_add_apply T i (h+2),
      iterate_add_apply T i (h+6),low,high]
    exact hit
  · exact ⟨paid,(iterate_settled (h+2) _).mp (low ▸ left),
      (iterate_settled (h+6) _).mp (high ▸ right)⟩

#print axioms ternary_clocks
#print axioms exceptional_crests
end CollatzConjecture.OriginalForwardCrestWindow
