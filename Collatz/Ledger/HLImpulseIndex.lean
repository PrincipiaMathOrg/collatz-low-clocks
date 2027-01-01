import Collatz.Ledger.HLImpulseParity

/-!
# One choice against every word satisfying the prefix inequalities

The required unit separation may depend on all letters of the word.
Neither unbounded separations nor periodicity of their sequence is assumed.
-/

namespace CollatzConjecture.HLImpulse

open HLScopeTwoRoot (F)
open HLPriority HLScopeFilter HLPrimePacket HLGridBound HLBlockRestart
open HLRestartMove (tile)
open HLScopeField (Light)

variable {z : F} {w e x c p m f : Seq} {n k j i r H L : ℕ} {K : List Test}

def Hit (H L : ℕ) : Prop :=
  H ≤ L ∧ ∃ z, HLScopeTwoRoot.Unit L z ∧ Available (gate z).holds

def Least (H : ℕ) (z : F) : Prop :=
  ∃ L, HLScopeTwoRoot.Unit L z ∧ H ≤ L ∧ ∀ i, Hit H i → L ≤ i

def test (H : ℕ) := menu (Least H)

theorem zone (u : HLScopeTwoRoot.Unit L z) (l : 3 ≤ L) : Zone z := by
  refine ⟨u.nz,u.sm,?_⟩
  have a := u.inverse (show 2 < L from l)
  rw [u.eq] at a
  exact a.ne'

theorem Hit.available (h : Hit H L) (lo : 3 ≤ H) : Available (test H).holds := by
  classical
  have p : ∃ i, Hit H i := ⟨L,h⟩
  obtain ⟨l,v,u,x,e,hx,esc,q⟩ := Nat.find_spec p
  exact ⟨x,e,hx,esc,v,⟨Nat.find p,u,l,fun _ t => Nat.find_min' p t⟩,zone u (lo.trans l),q⟩

theorem retained (h : Preferred (test H) K m f) (mem : test H ∈ K)
    (r : keep (tests K) f e) (lo : 3 ≤ H) (a : Hit H L) :
    ∃ k z, H ≤ k ∧ k ≤ L ∧ HLScopeTwoRoot.Unit k z ∧ Light (2*z) e := by
  obtain ⟨z,⟨k,u,b,q⟩,_,v⟩ := r (test H) (by simp [tests,mem]) (h.priority (a.available lo))
  exact ⟨k,z,b,q L a,u,v.1⟩

theorem tile_pos (p : ∀ j, 0 < w j) (u v i : ℕ) : 0 < tile w u v i := by
  unfold tile
  split_ifs <;> first | decide | exact p _

#print axioms zone
#print axioms Hit.available
#print axioms retained

/-- Any translation with a smooth ratio works under the displayed
bounds on the pauses. -/
theorem moved {a u v : ℕ}
    (pw : ∀ j, 0 < w j) (g : ∀ i<j, w i=1) (q : 1 < w j) (l : j<n)
    (dense : Dense w n H) (lo : 3 ≤ H) (r₀ : n ≤ r) (hr : H ≤ r)
    (ap : 0 < a)
    (cut : HLRestartAffine.Cut (HLRestartAffine.center a (2^u*3^v))
      (tile w (r+1) r) (tile w (r+1) 0) (r+1+n))
    (h : Preferred (test H) K m f) (mem : test H ∈ K)
    (keep₀ : keep (tests K) f e) (hx : Marks x e) (esc : HasUnboundedOrbit (x 0))
    (input : Train (tile w (r+1) r) (r+1+n) e c p)
    (wide : ∀ i, r+1+n ≤ p i)
    (enough : ∀ i, (j+(r+1))*excess (tile w (r+1) r) (r+1+n) ≤ p i) : False := by
  obtain ⟨b,o,t⟩ := output_root pw g q l r₀
  have entry := input.emit hx esc cut ap (fun i _ => tile_pos pw _ _ i) (by omega)
    (by simp [tile]) wide o.nz o.sm t
  obtain ⟨k,z,lk,uk,unit,v⟩ := retained h mem keep₀ lo
    (L:=j+(r+1)) ⟨by omega,b,o,entry⟩
  apply input.heavy hx esc unit.nz unit.sm (input_ne pw dense unit lk r) _ v
  intro i
  apply large_scale (tile_pos pw _ _) unit
  have a := (Nat.mul_le_mul_right _ uk).trans (enough i)
  omega

#print axioms moved

/-- Train starting directly at 2w, with at least N ones after each copy. -/
def Separated (w : Seq) (n N : ℕ) (e : Seq) : Prop :=
  ∃ c p, Train (tile w 1 0) (1+n) e c p ∧ ∀ i, N ≤ p i

/-- One preferred witness works for every core simultaneously.
The threshold varies with the core but not with the witness. -/
theorem threshold (lo : 3 ≤ H) (pw : ∀ j, 0 < w j)
    (g : ∀ i<j, w i=1) (q : 1 < w j) (l : j<n) (dense : Dense w n H) :
    ∃ N, ∀ {K m f e x}, Preferred (test H) K m f → test H ∈ K →
    keep (tests K) f e → Marks x e → HasUnboundedOrbit (x 0) → ¬ Separated w n N e := by
  obtain ⟨r,h,a,s,t,b,v⟩ := HLRestartMove.ratio (HLRestartMove.base_pos w n pw) (H+n) n
  let M := max (r+1+n) ((j+(r+1))*excess (tile w (r+1) r) (r+1+n))
  refine ⟨r+M,?_⟩
  rintro K m f e x pick mem retain hx esc ⟨c,p,u,wid⟩
  obtain ⟨k,c',p',train,large⟩ := u.borrow (r:=r) (k:=M) wid
  exact moved pw g q l dense lo (r:=r) (by omega) (by omega) b (u:=s) (v:=t)
    (by simpa only [Nat.zero_add] using HLRestartMove.shift 0 v) pick mem (retain.trans (keep_tail _ _ k))
    (HLScopeCommon.shift hx k) (HLScopeCommon.unb_shift hx esc k)
    train (fun i => (le_max_left _ _).trans (large i))
    (fun i => (le_max_right _ _).trans (large i))

def Avoid (H : ℕ) (e : Seq) : Prop :=
  ∀ w n j, (∀ i, 0 < w i) → (∀ i<j, w i=1) → 1 < w j → j<n →
    Dense w n H → ∃ N, ∀ i, ¬ Separated w n N (drop e i)

theorem avoid (lo : 3 ≤ H) (h : Preferred (test H) K m f) (mem : test H ∈ K)
    (r : keep (tests K) f e) (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) :
    Avoid H e := by
  intro w n j pw g q l dense
  obtain ⟨N,b⟩ := threshold lo pw g q l dense
  exact ⟨N,fun i => b h mem (r.trans (keep_tail _ _ i))
    (HLScopeCommon.shift hx i) (HLScopeCommon.unb_shift hx u i)⟩

#print axioms threshold
#print axioms avoid

def Close (w : Seq) (n H : ℕ) :=
  ∀ j<n, 1 < w j → j+1 < H ∨ ∃ i<j, 1 < w i ∧ j-i < H

theorem Close.dense (p : ∀ j, 0 < w j) (h : Close w n H) : Dense w n H := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro l z
    rcases h j l z with q|⟨i,m,b,a⟩
    · rw [Nat.mul_add,Nat.mul_one]
      omega
    have y := ih i m (by omega) b
    have u := excess_mono p (show i+1 ≤ j from m)
    rw [excess_step p] at u
    have c := Nat.mul_le_mul_left H (show excess w i+1+1 ≤ excess w j+1 by omega)
    rw [Nat.mul_succ H (excess w i+1)] at c
    omega

theorem close (lo : 3 ≤ H) (pw : ∀ j, 0 < w j) (second : ∃ j<n, 1 < w j)
    (cl : Close w n H) :
    ∃ N, ∀ {K m f e x}, Preferred (test H) K m f → test H ∈ K →
    keep (tests K) f e → Marks x e → HasUnboundedOrbit (x 0) → ¬ Separated w n N e := by
  obtain ⟨l,q⟩ := Nat.find_spec second
  refine threshold lo pw ?_ q l (cl.dense pw)
  intro i t
  have z := Nat.find_min second t
  have := pw i
  omega

#print axioms Close.dense
#print axioms close

end CollatzConjecture.HLImpulse
