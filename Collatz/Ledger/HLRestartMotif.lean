import Collatz.Ledger.HLRestartMove

/-!
# Every repeated onset-2 motif with a sufficiently long unit separator

A single fixed right-buffer priority handles every motif with
another nonunit near its leading 2. The required unit separation
can depend on the motif. There is no upper bound on the pauses.
-/

namespace CollatzConjecture.HLRestartMotif

open HLScopeFilter HLScopeRange HLPriority HLPrimePacket HLGridBound
open HLRestartAffine HLRestartPalette HLRestartMove HLRestartPads

variable {e f x g m w c p : Seq} {L : List Test}
variable {a b H K N i n d r t j : ℕ}

/-- Source chunks consist of p_i+r unit gaps followed by 2 and
the first n symbols of w. -/
structure Input (w : Seq) (n r : ℕ) (e c p : Seq) : Prop extends Boundaries c p where
  len : ∀ i, c (i+1)=c i+(p i+r+1+n)
  read : ∀ i j, j<p i+r+1+n → e (c i+j)=tile w (p i+r+1) (p i+r) j

def Train (w : Seq) (n r : ℕ) (e : Seq) : Prop := ∃ c p, Input w n r e c p

def Output (w : Seq) (n r : ℕ) (f c p : Seq) : Prop :=
  ∀ i j, j<p i+r+1+n → f (c i+j)=tile w (p i+r+1) (p i) j

theorem Input.map (v : Input w n r e c p) : ∃ f, Output w n r f c p := by
  classical
  choose loc l u using v.toBoundaries.locate
  let f (j : ℕ) := tile w (p (loc j)+r+1) (p (loc j)) (j-c (loc j))
  refine ⟨f,fun i j t => ?_⟩
  have lo := l (c i+j)
  have hi := u (c i+j)
  have len := v.len i
  have eq : loc (c i+j)=i := by
    apply le_antisymm
    · by_contra! b
      have : c (i+1) ≤ c (loc (c i+j)) := v.inc.monotone b
      omega
    by_contra! b
    have : c (loc (c i+j)+1) ≤ c i := v.inc.monotone b
    omega
  simp [f,eq]

theorem Input.bad (v : Input w n r e c p) (dn : d<n) (dh : d<H) (hit : 1<w d) :
    ¬ Pad H e := by
  intro pad
  obtain ⟨j,_,left,m,right⟩ := pad (n+1)
  obtain ⟨i,lo,hi⟩ := v.toBoundaries.locate (j+(n+1))
  rw [v.len] at hi
  have lead : e (c i+(p i+r))=2 := by rw [v.read i _ (by omega)]; simp [tile]
  rcases lt_trichotomy (j+(n+1)) (c i+(p i+r)) with u|eq|u
  · have h := v.read i (j+(n+1)-c i) (by omega)
    rw [Nat.add_sub_of_le lo,tile,ite_eq_left (by omega),ite_eq_right (by omega)] at h
    omega
  · have t := v.read i (p i+r+1+d) (by omega)
    rw [tile,ite_eq_right (by omega),Nat.add_sub_cancel_left] at t
    have z := right (c i+(p i+r+1+d)) (by omega) (by omega)
    omega
  have := left (c i+(p i+r)) (by omega) (by omega)
  omega

theorem Output.pad (v : Input w n r e c p) (z : Output w n r f c p)
    (hr : H ≤ r) : Pad H f := by
  intro k
  obtain ⟨i,u⟩ := v.long (2*k)
  have read (j : ℕ) (a : c i ≤ j) (b : j < c i+p i+r+1) :
      f j=if j=c i+p i then 2 else 1 := by
    have t := z i (j-c i) (by omega)
    rw [Nat.add_sub_of_le a,tile,ite_eq_left (by omega)] at t
    rw [t]
    split_ifs <;> omega
  refine ⟨c i+p i-k,by omega,fun j l t => ?_,?_,fun j l t => ?_⟩
  · rw [read j (by omega) (by omega),ite_eq_right (by omega)]
  · rw [read _ (by omega) (by omega),ite_eq_left (by omega)]
  rw [read j (by omega) (by omega),ite_eq_right (by omega)]

theorem Output.bounds (v : Input w n r e c p) (z : Output w n r f c p)
    (hw : ∀ i, 0<w i) : (∀ i, 0<f i) ∧ Bounded f := by
  let B := max 2 ((Finset.range n).sup w)
  have t (j : ℕ) : 0<f j ∧ f j≤B := by
    obtain ⟨i,l,u⟩ := v.toBoundaries.locate j
    rw [v.len] at u
    have g := z i (j-c i) (by omega)
    rw [Nat.add_sub_of_le l] at g
    rw [g,tile]
    split_ifs
    · exact ⟨by decide,le_max_left _ _⟩
    · exact ⟨by decide,le_trans (by decide : 1≤2) (le_max_left _ _)⟩
    exact ⟨hw _,le_trans (Finset.le_sup (f:=w) (Finset.mem_range.mpr (by omega))) (le_max_right _ _)⟩
  exact ⟨fun j => (t j).1,B,fun j => (t j).2⟩

theorem Output.cuts (v : Input w n r e c p) (z : Output w n r f c p)
    (eq : (b:ℤ)*(2^r*base w n+2*3^n*(3^r-2^r))=(a:ℤ)*(2^r*base w n))
    (i : ℕ) : Cut (center a b) e f (c i) := by
  induction i with
  | zero => rw [v.start]; exact ⟨rfl,by simp [date,HLBlockRestart.offset]⟩
  | succ i ih =>
    rw [v.len]
    apply ih.join
    have a₁ := congruent (e:=drop e (c i)) (v.read i)
    have a₂ := congruent (e:=drop f (c i)) (z i)
    have t := HLRestartMove.shift (p i) eq
    constructor
    · exact a₂.1.trans (t.time.trans a₁.1.symm)
    rw [a₁.1,a₁.2,a₂.2]
    exact t.scale

theorem no_kept (h : Preferred (test K N H) L m g) (mem : test K N H ∈ L)
    (j : keep (tests L) g e) (hx : Marks x e) (esc : HasUnboundedOrbit (x 0))
    (hw : ∀ i, 0<w i) (dn : d<n) (dh : d<H) (hit : 1<w d)
    (hr : H ≤ r) (ap : 0<a)
    (eq : ((2^i*3^t:ℕ):ℤ)*(2^r*base w n+2*3^n*(3^r-2^r))=(a:ℤ)*(2^r*base w n))
    (train : Train w n r e) : False := by
  obtain ⟨c,p,v⟩ := train
  obtain ⟨f,z⟩ := v.map
  obtain ⟨po,b⟩ := z.bounds v hw
  exact v.bad dn dh hit (HLRestartPads.cuts h mem j hx esc po b (z.pad v hr) ap
    (r:=i) (t:=t) (fun k => ⟨c k,v.inc.id_le k,z.cuts v eq k⟩))

theorem threshold (hw : ∀ i, 0<w i) (dn : d<n) (dh : d<H) (hit : 1<w d) :
    ∃ r ≥ H, ∀ {K N : ℕ} {L : List Test} {m g x e : Seq},
      Preferred (test K N H) L m g → test K N H ∈ L →
      keep (tests L) g e → Marks x e → HasUnboundedOrbit (x 0) → ¬Train w n r e := by
  obtain ⟨r,hr,a,s,t,ap,eq⟩ := ratio (base_pos w n hw) H n
  exact ⟨r,hr,fun h mem j hx esc => no_kept h mem j hx esc hw dn dh hit hr ap eq⟩

#print axioms Input.map
#print axioms Input.bad
#print axioms Output.pad
#print axioms Output.bounds
#print axioms Output.cuts
#print axioms no_kept
#print axioms threshold

end CollatzConjecture.HLRestartMotif
