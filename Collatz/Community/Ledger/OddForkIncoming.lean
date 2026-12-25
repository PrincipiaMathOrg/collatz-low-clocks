import Collatz.Community.Ledger.OddForkConvergence
import Collatz.Community.Ledger.OddForkDelay
import Collatz.Community.Ledger.ShortcutBasics

/- Cut an incoming path just before its last h odd steps. Its final
   segment is a translated inverse path from -1. Keep the clock and the
   incoming edge, so the same description works in both directions. -/
namespace CollatzConjecture.OddForkIncoming
open Function NegativePrefix FirstForkClock OddForkFour
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Every admissible negative path gives a positive arrival at the other edge. -/
theorem extension {h n z e u : ℕ} {w : List Bool} (hd : 2^h ∣ n+1)
    (p : Path w e u) (hw : w.length=h+e) (he : 0<e) (hz : z+u=2^e*(n+1)) :
    shortcutStep^[h+e-1] z=2*shortcutStep^[h] n := by
  obtain ⟨v,hv⟩ := hd
  have hvp : 0<v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
  have hz' : z+u=2^w.length*v := by
    rw [hw,add_comm h e,pow_add,mul_assoc,← hv]
    exact hz
  have hx := shortcutIterate_two_pow_mul_sub_one h v
  rw [← hv,Nat.add_sub_cancel] at hx
  have hl := lift_positive p hvp hw he hz'
  rwa [hw,← hx] at hl

theorem same {h n z e u : ℕ} {w : List Bool} (hd : 2^h ∣ n+1)
    (p : Path w e u) (hw : w.length=h+e) (he : 0<e) (hz : z+u=2^e*(n+1)) :
    ReachesOne z ↔ ReachesOne n := by
  rw [reachesOne_shortcutIterate (h+e-1) z,extension hd p hw he hz,
    reachesOne_shortcutStep (2*_),shortcutStep_two_mul,← reachesOne_shortcutIterate]

/-- For each of the fourteen starts this covers every such inverse branch
    and every initial odd run that takes a visitor into that branch. -/
theorem families {h e u a v : ℕ} {w : List Bool} (t : ℕ) (ht : t<14)
    (hh : h≤45) (p : Path w e u) (hw : w.length=h+e) (he : 0<e) (hv : 0<v)
    (hz : 3^a*v+u=2^e*(long t+1)+1) : ReachesOne (2^a*v-1) := by
  have hd : 2^45 ∣ long t+1 := by unfold long; norm_num; omega
  have hvp : 0<3^a*v := by positivity
  rw [shortcutLabel_two_pow_mul_sub_one reachesOne_shortcutStep a v]
  apply (same ((pow_dvd_pow 2 hh).trans hd) p hw he (by omega : 3^a*v-1+u=2^e*(long t+1))).mpr
  exact OddForkConvergence.reaches t ((illustration t).1.mpr ht)

/-- Keep exactly the last h odd departures. -/
private theorem cut {h j m : ℕ} (hh : 0<h) (hk : h ≤ shortcutOddCount j m) :
    ∃ r l, j=r+l ∧ shortcutOddCount l (shortcutStep^[r] m)=h ∧
      ¬Even (shortcutStep^[r] m) := by
  induction j generalizing m with
  | zero => simp [shortcutOddCount] at hk; omega
  | succ j ih =>
    by_cases hs : h ≤ shortcutOddCount j (shortcutStep m)
    · obtain ⟨r,l,hj,hl,ho⟩ := ih hs
      refine ⟨r+1,l,by omega,?_⟩
      rw [iterate_succ_apply]
      exact ⟨hl,ho⟩
    · refine ⟨0,j+1,by omega,?_⟩
      rw [iterate_zero_apply,shortcutOddCount]
      rw [shortcutOddCount] at hk
      split_ifs at hk ⊢ with hm
      · omega
      · exact ⟨by omega,hm⟩

/-- A necessary and sufficient condition with no restriction on the
    earlier part of the visitor. The entry at step j+1 is an even step. -/
theorem arrival_iff {h n m j : ℕ} (hh : 0<h) (hd : 2^h ∣ n+1) (hm : m<n) :
    shortcutStep^[j] m=2*shortcutStep^[h] n ↔
    ∃ r w e u, Path w e u ∧ w.length=h+e ∧ 0<e ∧ r+(h+e)=j+1 ∧
      ¬Even (shortcutStep^[r] m) ∧ shortcutStep^[r] m+u=2^e*(n+1) := by
  constructor
  · intro he
    obtain ⟨v,hv⟩ := hd
    have hvp : 0<v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
    have hx := shortcutIterate_two_pow_mul_sub_one_add_one h hvp
    rw [← hv,Nat.add_sub_cancel] at hx
    have hk : h ≤ shortcutOddCount j m := by
      by_contra! hlt
      have hb := ceiling (j:=j) (m:=m) (u:=h) hlt.le
      rw [he] at hb
      have hl := hb.trans (Nat.mul_le_mul_left _ (show m+1≤n from hm))
      have hw : 2^h*(shortcutStep^[h] n+1)=3^h*(n+1) := by
        rw [hx,hv]; ring
      have hpos : 0<3^h := by positivity
      linarith only [hw,hl,hpos,Nat.zero_le (2^h*shortcutStep^[h] n)]
    obtain ⟨r,l,hr,hl,ho⟩ := cut hh hk
    rw [hr,add_comm,iterate_add_apply] at he
    obtain ⟨w,e,u,hp,hw,hk',hu,_,hf⟩ :=
      OddForkDelay.shadow he (by rw [hl]; exact ⟨v,hx⟩)
    rw [hl] at hk' hf
    have hepos : 0<e := by
      have hub := (bounds hp).2
      by_contra! hh'
      rw [show e=0 by omega,pow_zero] at hub
      omega
    refine ⟨r,w,e,u,hp,by omega,hepos,by omega,ho,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3^h by positivity)
    rw [hf,← hk',pow_add,hx,hv]
    ring
  · rintro ⟨r,w,e,u,p,hw,he,hj,_,hz⟩
    rw [show j=h+e-1+r by omega,iterate_add_apply]
    exact extension hd p hw he hz

/-- Concrete mixed visitors from the fourth-step construction.
    Their convergence now follows directly from the common branch. -/
def visitor (t : ℕ) := 62647600692312342527 + 147573952589676412928*t

theorem fourth (t : ℕ) : 0<visitor t ∧ visitor t<long t ∧
    shortcutStep^[26] (visitor t)=shortcutStep^[4] (long t) ∧
    (long t<2^71 → ReachesOne (visitor t)) := by
  have p16 : Path [true,true,true,true] 4 16 :=
    .dbl (.dbl (.dbl (.dbl .root rfl) rfl) rfl) rfl
  have p11 := Path.odd (v:=11) p16 (by decide) rfl
  have p88 := Path.dbl (Path.dbl (Path.dbl p11 rfl) rfl) rfl
  have p59 := Path.odd (v:=59) p88 (by decide) rfl
  have p79 := Path.odd (v:=79) (Path.dbl p59 rfl) (by decide) rfl
  have p := Path.odd (v:=53) p79 (by decide) rfl
  let v := 3823706096942892 + 2^53*t
  have he : visitor t=2^14*v-1 := by unfold visitor v; norm_num; omega
  have hv : 0<v := by unfold v; positivity
  have hz : 3^14*v+53=2^8*(long t+1)+1 := by unfold long v; ring
  have hd : 2^4 ∣ long t+1 := by unfold long; norm_num; omega
  refine ⟨by unfold visitor; omega,by unfold visitor long; omega,?_,?_⟩
  · have hvp : 0<3^14*v := by positivity
    have h := extension hd p rfl (by decide) (by omega : 3^14*v-1+53=2^8*(long t+1))
    rw [he,show 26=(4+8-1+1)+14 by decide,iterate_add_apply,
      shortcutIterate_two_pow_mul_sub_one,iterate_succ_apply',h,shortcutStep_two_mul]
  · intro hu
    rw [he]
    exact families (h:=4) t ((illustration t).1.mp hu) (by decide) p rfl (by decide) hv hz

#print axioms arrival_iff
#print axioms families
#print axioms fourth
end CollatzConjecture.OddForkIncoming
