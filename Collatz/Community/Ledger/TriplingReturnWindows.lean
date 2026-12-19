import Collatz.Community.Ledger.TriplingJointExit
import Collatz.Community.Ledger.ForwardFreeHalving
import Collatz.Community.Ledger.TowerJumpLevelFour

/-! A finite but cofactor-dependent forward return gap suffices.
No uniform bound across different cofactors, and no bound at all on the
two orbit clocks at a return, is assumed. -/
namespace CollatzConjecture.TriplingReturnWindows
open Function TriplingJointExit TriplingMersenneIndexPrecision
open OneFamilyChainEndToEnd

def crest (m h : ℕ) := 3^h*m-1

private theorem adjacent {c t : ℕ} (oc : Odd c)
    (h : shortcutStep^[t] (c-1) = shortcutStep^[t] (27*c-1))
    (k : shortcutStep^[t] (3*c-1) = shortcutStep^[t] (27*(3*c)-1)) :
    shortcutStep^[2+t] (c-1) = shortcutStep^[2+t] (3*c-1) := by
  have free (x : ℕ) (p : x%4=3) :
      shortcutStep^[2+t] (x-1) = shortcutStep^[2+t] (3*x-1) := by
    rw [add_comm 2 t,iterate_add_apply _ t,iterate_add_apply _ t,
        ForwardFreeHalving.two_meet _ p]
  by_cases a : c%4=3
  · exact free _ a
  have b : (27*c)%4=3 := by obtain ⟨v,hv⟩ := oc; omega
  have r := free _ b
  rw [iterate_add_apply _ 2,iterate_add_apply _ 2,h,k,show 27*(3*c)=3*(27*c) by ring]
  simpa only [iterate_add_apply] using r

/-- Arbitrarily wide blocks of equal labels, on a progression of starting
heights. A single clock witnesses every adjacent equality in the block. -/
theorem windows (m : ℕ) (om : Odd m) (N W : ℕ) :
    ∃ b D t : ℕ, N ≤ b ∧ 0 < D ∧ ∀ z i : ℕ, i ≤ W →
      shortcutStep^[t] (crest m (b+D*z+i)) =
        shortcutStep^[t] (crest m (b+D*z+i+1)) := by
  let ms := (List.range (W+2)).map (fun i => 3^i*m)
  have mp : 0 < m := by obtain ⟨u,hu⟩ := om; omega
  have pos : ∀ v ∈ ms, 0 < v := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    positivity
  obtain ⟨a,S,t,ps,all⟩ := indices ms pos 0 1 N (by decide)
  have na : N ≤ a := by simpa using (all 0).1
  refine ⟨250+4374*a,4374*S,2+t,by omega,by omega,?_⟩
  intro z i hi
  let u := 250+4374*a+4374*S*z
  have hit (l : ℕ) (hl : l ≤ W+1) :
      shortcutStep^[t] (3^(u+l)*m-1) = shortcutStep^[t] (27*(3^(u+l)*m)-1) := by
    have h := (all z).2.2 (3^l*m) (List.mem_map.mpr ⟨l,List.mem_range.mpr (by omega),rfl⟩)
    have eq : 3^(u+l)*m = centerPower (a+S*z)*(3^l*m) := by
      unfold centerPower
      rw [show 250+4374*(a+S*z)=u by dsimp [u]; ring,pow_add,mul_assoc]
    rw [eq]
    exact h
  have h := hit (i+1) (by omega)
  have e : 3^(u+(i+1))*m = 3*(3^(u+i)*m) := by rw [←add_assoc,pow_succ]; ring
  rw [e] at h
  unfold crest
  rw [add_assoc (250+4374*a+4374*S*z) i 1]
  change shortcutStep^[2+t] (3^(u+i)*m-1) = shortcutStep^[2+t] (3^(u+(i+1))*m-1)
  rw [e]
  exact adjacent (((by decide : Odd (3:ℕ)).pow).mul om) (hit i (by omega)) h

/-- An ordinary return to any one of the next W levels. -/
def Returns (m h W : ℕ) : Prop :=
  ∃ k, h < k ∧ k ≤ h+W ∧ ∃ a b : ℕ,
    shortcutStep^[a] (crest m h) = shortcutStep^[b] (crest m k)

theorem constant_of_returns {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {m W : ℕ} (om : Odd m)
    (ret : ∀ h, 4 ≤ h → Returns m h W) (H : ℕ) (p : 4 ≤ H) :
    P (crest m H) ↔ P (crest m (H+1)) := by
  obtain ⟨b,D,t,large,_,all⟩ := windows m om (H+1) W
  have slab (i : ℕ) (hi : i ≤ W) : P (crest m (b+i)) ↔ P (crest m b) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e : shortcutStep^[t] (crest m (b+i)) =
          shortcutStep^[t] (crest m (b+i+1)) := by simpa using all 0 i (by omega)
      have f := label_iterate inv t (crest m (b+i))
      rw [e] at f
      rw [← add_assoc]
      exact ((label_iterate inv t _).trans f.symm).trans (ih (by omega))
  have descend (d h : ℕ) (ph : 4 ≤ h) (lo : b ≤ h+d) (hi : h ≤ b+W) :
      P (crest m h) ↔ P (crest m b) := by
    induction d generalizing h with
    | zero =>
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ h by omega)
      exact slab i (by omega)
    | succ d ih =>
      by_cases bh : b ≤ h
      · exact ih h ph (by omega) hi
      obtain ⟨k,lt,up,a,c,e⟩ := ret h ph
      have f := label_iterate inv a (crest m h)
      rw [e] at f
      exact (f.trans (label_iterate inv c _).symm).trans (ih k (by omega) (by omega) (by omega))
  exact (descend b H p (by omega) (by omega)).trans
    (descend b (H+1) (by omega) (by omega) (by omega)).symm

def BoundedReturns : Prop := ∀ m, Odd m → ∃ W, ∀ h, 4 ≤ h → Returns m h W

theorem collatz_iff_returns : (∀ n, 0 < n → ReachesOne n) ↔ BoundedReturns := by
  constructor
  · intro all m om
    have mp : 0 < m := by obtain ⟨v,hv⟩ := om; omega
    have pos (h : ℕ) (p : 4 ≤ h) : 0 < crest m h := by
      have a := Nat.pow_le_pow_right (by decide : 0 < 3) p
      have b := Nat.le_mul_of_pos_right (3^h) mp
      unfold crest; omega
    refine ⟨1,fun h ph => ?_⟩
    obtain ⟨i,hi⟩ := (reachesOne_iff_shortcut _).mp (all _ (pos h ph))
    obtain ⟨j,hj⟩ := (reachesOne_iff_shortcut _).mp (all _ (pos (h+1) (by omega)))
    exact ⟨h+1,by omega,le_rfl,i,j,hi.trans hj.symm⟩
  intro ret
  apply TowerJumpLevelFour.collatz_iff_binary.mpr
  intro u hu
  obtain ⟨a,m,om,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hu.ne'
  have mp : 0 < m := by obtain ⟨v,hv⟩ := om; omega
  obtain ⟨W,hW⟩ := ret m om
  have inv := reachesOne_shortcut_invariant
  have f (d : ℕ) : ReachesOne (2^d*m-1) ↔ ReachesOne (crest m d) := by
    have link := label_iterate inv d (2^d*m-1)
    rw [ForwardFreeHalving.iterate_pow_two _ _ mp] at link
    exact link
  rw [show 16*(2^a*m)=2^(4+a)*m by rw [pow_add]; ring,
      show 32*(2^a*m)=2^(4+a+1)*m by rw [pow_succ,pow_add]; ring]
  exact ((f (4+a)).trans ((constant_of_returns inv om hW (4+a) (by omega)).trans
    (f (4+a+1)).symm)).mp

#print axioms windows
#print axioms collatz_iff_returns
end CollatzConjecture.TriplingReturnWindows
