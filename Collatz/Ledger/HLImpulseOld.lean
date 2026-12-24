import Collatz.Ledger.HLImpulsePacket
import Collatz.Ledger.HLRestartMotif

/-!
# Matching the two choices of priority

Whenever a bounded escape has arbitrarily long unit runs ending
in two, use the right buffer. If neither gate is available,
a sufficiently separated train itself produces a new response.
-/

namespace CollatzConjecture.HLImpulse

open HLPriority HLScopeFilter HLPrimePacket HLGridBound HLBlockRestart
open HLFlatPrimitive (Twos)
open HLRestartMove (tile)

variable {e w x m g p c : Seq} {n r j K N H : ℕ} {L : List Test}

theorem Train.right (h : Train (tile w 1 0) (1+n) e c p)
    (wide : ∀ i, r ≤ p i) (t : Twos e) :
    HLRestartMotif.Train w n r (drop e (1+n)) := by
  let q i := p i-r
  have eq (i : ℕ) : q i+r=p i := Nat.sub_add_cancel (wide i)
  have long (M : ℕ) : ∃ i, M ≤ q i := by
    obtain ⟨a,_,u,_⟩ := t (M+r+1+n)
    obtain ⟨i,l,b⟩ := h.toLayout.locate a
    have hi : a+(M+r+1+n) ≤ c (i+1) := by
      by_contra! lt
      have v := u _ b.le lt
      rw [h.first (by omega) (by simp [tile])] at v
      omega
    have := eq i
    have := h.len i
    exact ⟨i,by omega⟩
  refine ⟨c,q,⟨⟨h.start,h.inc,long⟩,fun i => ?_,?_⟩⟩
  · rw [eq,h.len]
    omega
  intro i j a
  rw [eq] at a
  rw [drop,eq]
  by_cases s : j<p i
  · rw [h.quiet (i:=i) (by omega) (by rw [h.len];omega),tile,ite_eq_left (by omega),
      ite_eq_right (by omega)]
  rw [show 1+n+(c i+j)=c (i+1)+(j-p i) by rw [h.len]; omega,
    h.read (i+1) _ (by omega),ite_eq_left (by omega),tile,tile]
  split_ifs <;> first | rfl | omega

theorem old_twos (pos : 0 < N)
    (h : Preferred (HLRestartPads.test K N H) L m g)
    (mem : HLRestartPads.test K N H ∈ L) (w₀ : keep (tests L) g e)
    (av : Available HLTwosPriority.preferred.holds) : Twos e := by
  by_cases a : Available (HLRestartPads.gate H).holds
  · exact (HLRestartPads.selected h mem w₀ a).1
  unfold HLRestartPads.test at h mem
  simp only [a,↓reduceIte] at h mem
  exact (HLRestartModuli.selected pos h mem w₀ av).1

theorem old_avoid (pos : 0 < N)
    (h : Preferred (HLRestartPads.test K N H) L m g)
    (mem : HLRestartPads.test K N H ∈ L) (w₀ : keep (tests L) g e)
    (hx : Marks x e) (esc : HasUnboundedOrbit (x 0))
    (av : Available HLTwosPriority.preferred.holds) : Avoid H e := by
  have t := old_twos pos h mem w₀ av
  intro w n j pw a b l d
  have q := d j l b
  rw [ex_zero pw a] at q
  simp only [Nat.zero_add,Nat.mul_one] at q
  obtain ⟨r,_,f⟩ := HLRestartMotif.threshold pw l (show j<H by omega) b
  refine ⟨r,?_⟩
  rintro i ⟨c,p,h₀,u⟩
  have hy := HLScopeCommon.shift hx i
  have v := HLScopeCommon.unb_shift hx esc i
  exact f h mem ((w₀.trans (keep_tail _ _ i)).trans (keep_tail _ _ (1+n)))
    (HLScopeCommon.shift hy (1+n)) (HLScopeCommon.unb_shift hy v (1+n))
    (h₀.right u (t.tail i))

#print axioms Train.right
#print axioms old_twos
#print axioms old_avoid

theorem produces (lo : 3 ≤ H) (pw : ∀ i, 0 < w i)
    (g₀ : ∀ i<j, w i=1) (q : 1 < w j) (l : j<n) :
    ∃ M, ∀ {x e}, Marks x e → HasUnboundedOrbit (x 0) →
      Separated w n M e → Available (test H).holds := by
  obtain ⟨r,h,a,s,t,b,v⟩ := HLRestartMove.ratio (HLRestartMove.base_pos w n pw) (H+n) n
  refine ⟨r+(r+1+n),?_⟩
  rintro x e hx esc ⟨c,p,u,wid⟩
  obtain ⟨k,c',p',train,large⟩ := u.borrow (r:=r) (k:=r+1+n) wid
  obtain ⟨z,o,m⟩ := output_root (r:=r) pw g₀ q l (by omega)
  apply Hit.available (L:=j+(r+1)) _ lo
  refine ⟨by omega,z,o,?_⟩
  exact train.emit (a:=a) (r:=s) (t:=t) (v:=tile w (r+1) 0)
    (HLScopeCommon.shift hx k) (HLScopeCommon.unb_shift hx esc k)
    (by simpa only [Nat.zero_add] using HLRestartMove.shift 0 v)
    b (fun i _ => tile_pos pw _ _ i) (by omega) (by simp [tile]) large o.nz o.sm m

theorem absent_avoid (lo : 3 ≤ H) (no : ¬ Available (test H).holds)
    (hx : Marks x e) (esc : HasUnboundedOrbit (x 0)) : Avoid H e := by
  intro w n j pw g₀ q l _
  obtain ⟨M,h⟩ := produces lo pw g₀ q l
  exact ⟨M,fun i t => no (h (HLScopeCommon.shift hx i)
    (HLScopeCommon.unb_shift hx esc i) t)⟩

#print axioms produces
#print axioms absent_avoid

end CollatzConjecture.HLImpulse
