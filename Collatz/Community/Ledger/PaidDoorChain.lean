import Collatz.Community.Ledger.MersenneAdjacentPrice
namespace CollatzConjecture.PaidDoorChain
open Function MixedNamedEvenHelper MersenneFiveWords
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

/-! Bidirectional paid-door chains at one caller.
A walk is a finite list of steps. An `edge j l y` step is an ordinary orbit contact
`T^j a = T^l y` with its own clocks. An `up` step crosses the door of a paid donor `a`
to `9a-1`; a `down x` step crosses the door of a paid donor `x` from `9x-1` back to `x`.
Every donor is budgeted at the single caller `N`: `0 < x`, `x % 9 = 1`, `W x < W N`. -/

inductive Step
  | edge (j l y : ℕ)
  | up
  | down (x : ℕ)

def Paid (W : ℕ → ℕ) (N x : ℕ) : Prop := 0<x ∧ x%9=1 ∧ W x<W N

def Walk (W : ℕ → ℕ) (N : ℕ) : ℕ → List Step → ℕ → Prop
  | a, [], b => a=b
  | a, .edge j l y :: s, b => shortcutStep^[j] a=shortcutStep^[l] y ∧ Walk W N y s b
  | a, .up :: s, b => Paid W N a ∧ Walk W N (9*a-1) s b
  | a, .down x :: s, b => Paid W N x ∧ a=9*x-1 ∧ Walk W N x s b

theorem lab {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (j n : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

/-- Main composition: any walk of paid doors and clocked contacts at caller `N`
transports an invariant property from its start to its end. -/
theorem walk_iff {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {W : ℕ→ℕ} {N : ℕ}
    (below : ∀ x,0<x → x%9=1 → W x<W N → (P x ↔ P (9*x-1))) :
    ∀ (s : List Step) (a b : ℕ),Walk W N a s b → (P a ↔ P b) := by
  intro s
  induction s with
  | nil => intro a b h;rw [show a=b from h]
  | cons st s ih =>
    intro a b h
    cases st with
    | edge j l y =>
      obtain ⟨e,w⟩:=h
      exact ((lab inv j a).trans (by rw [e];exact (lab inv l y).symm)).trans (ih y b w)
    | up =>
      obtain ⟨⟨p,u,c⟩,w⟩:=h
      exact (below a p u c).trans (ih _ b w)
    | down x =>
      obtain ⟨⟨p,u,c⟩,e,w⟩:=h
      rw [e];exact (below x p u c).symm.trans (ih x b w)

theorem walk_append (W : ℕ→ℕ) (N : ℕ) :
    ∀ (s t : List Step) (a b c : ℕ),Walk W N a s b → Walk W N b t c → Walk W N a (s++t) c := by
  intro s
  induction s with
  | nil => intro t a b c h k;rw [show a=b from h];exact k
  | cons st s ih =>
    intro t a b c h k
    cases st with
    | edge j l y => exact ⟨h.1,ih t y b c h.2 k⟩
    | up => exact ⟨h.1,ih t _ b c h.2 k⟩
    | down x => exact ⟨h.1,h.2.1,ih t x b c h.2.2 k⟩

/-- Budgets transfer to any caller at least as expensive. -/
theorem walk_mono {W : ℕ→ℕ} {N N' : ℕ} (le : W N≤W N') :
    ∀ (s : List Step) (a b : ℕ),Walk W N a s b → Walk W N' a s b := by
  intro s
  induction s with
  | nil => intro a b h;exact h
  | cons st s ih =>
    intro a b h
    cases st with
    | edge j l y => exact ⟨h.1,ih y b h.2⟩
    | up => exact ⟨⟨h.1.1,h.1.2.1,lt_of_lt_of_le h.1.2.2 le⟩,ih _ b h.2⟩
    | down x => exact ⟨⟨h.1.1,h.1.2.1,lt_of_lt_of_le h.1.2.2 le⟩,h.2.1,ih x b h.2.2⟩

/-! Affine contacts: one Boolean check certifies a contact on a whole progression. -/

def contact (x y : Form) (j l : ℕ) : Bool := decide (
  x.2%2^j=0 ∧ y.2%2^l=0 ∧ shortcutStep^[j] x.1=shortcutStep^[l] y.1 ∧
  shortcutSlope j x.1*(x.2/2^j)=shortcutSlope l y.1*(y.2/2^l))

theorem affine_iterate (v : Form) (i k : ℕ) (hh : v.2%2^i=0) :
    shortcutStep^[i] (val k v)=shortcutStep^[i] v.1+shortcutSlope i v.1*(v.2/2^i)*k := by
  have e:=Nat.mod_add_div v.2 (2^i)
  rw [hh,zero_add] at e
  unfold val
  conv_lhs => rw [←e,Nat.mul_assoc,shortcutIterate_add_pow]
  rw [Nat.mul_assoc]

theorem affine_contact {x y : Form} {j l : ℕ} (h : contact x y j l=true) (k : ℕ) :
    shortcutStep^[j] (val k x)=shortcutStep^[l] (val k y) := by
  obtain ⟨hx,hy,eq,sl⟩:=of_decide_eq_true h
  rw [affine_iterate x j k hx,affine_iterate y l k hy,eq,sl]

/-! The four-donor chain on the full original cofactor (s = 5103 mod 6561). -/

def N (q : ℕ) := 161862909952+278628139008*q
def FN32 : Form := (5058215935,8707129344)
def FN8 : Form := (20232863743,34828517376)
def FA : Form := (107908606612,185752092672)
def FA9 : Form := (971177459507,1671768834048)
def FC : Form := (31972920436,55037657088)
def FC9 : Form := (287756283923,495338913792)
def FE : Form := (16841702539,28991029248)
def FE9 : Form := (151575322850,260919263232)
def FB : Form := (89822415835,154618822656)
def FB9 : Form := (808401742514,1391569403904)

theorem contacts (q : ℕ) :
    shortcutStep^[0] (val q FN32)=shortcutStep^[6] (val q FA) ∧
    shortcutStep^[14] (val q FA9)=shortcutStep^[17] (val q FC) ∧
    shortcutStep^[23] (val q FC9)=shortcutStep^[30] (val q FE9) ∧
    shortcutStep^[24] (val q FE)=shortcutStep^[28] (val q FB9) ∧
    shortcutStep^[18] (val q FB)=shortcutStep^[0] (val q FN8) :=
  ⟨affine_contact (by decide +kernel) q,affine_contact (by decide +kernel) q,
   affine_contact (by decide +kernel) q,affine_contact (by decide +kernel) q,
   affine_contact (by decide +kernel) q⟩

def word (q : ℕ) : List Step :=
  [.edge 0 6 (val q FA),.up,.edge 14 17 (val q FC),.up,.edge 23 30 (val q FE9),
   .down (val q FE),.edge 24 28 (val q FB9),.down (val q FB),.edge 18 0 (val q FN8)]

theorem budget (q : ℕ) :
    Paid EvenCoverActualParent.W (N q-12) (val q FA) ∧
    Paid EvenCoverActualParent.W (N q-12) (val q FC) ∧
    Paid EvenCoverActualParent.W (N q-12) (val q FE) ∧
    Paid EvenCoverActualParent.W (N q-12) (val q FB) := by
  have hN : normal (N q-12) := by
    left;unfold N;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,hm⟩;omega
  have fN:=MersenneAdjacentPrice.exact_fee hN
  have hA : normal (val q FA) := by
    left;unfold val FA;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,hm⟩;omega
  have hC : normal (val q FC) := by
    left;unfold val FC;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,hm⟩;omega
  have hE : normal (val q FE) := by
    right;unfold val FE;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,hm⟩;omega
  have hB : normal (val q FB) := by
    right;unfold val FB;refine ⟨by omega,?_,by omega⟩;rintro ⟨m,hm⟩;omega
  unfold Paid
  rw [MersenneAdjacentPrice.exact_fee hA,MersenneAdjacentPrice.exact_fee hC,
    MersenneAdjacentPrice.exact_fee hE,MersenneAdjacentPrice.exact_fee hB,fN]
  unfold val FA FC FE FB N
  omega

theorem walk (q : ℕ) : Walk EvenCoverActualParent.W (N q-12) (N q/32-1) (word q) (N q/8-1) := by
  obtain ⟨c0,c1,c2,c3,c4⟩:=contacts q
  obtain ⟨pA,pC,pE,pB⟩:=budget q
  have a0 : N q/32-1=val q FN32 := by unfold N val FN32;omega
  have a1 : 9*val q FA-1=val q FA9 := by unfold val FA FA9;omega
  have a2 : 9*val q FC-1=val q FC9 := by unfold val FC FC9;omega
  have a3 : 9*val q FE-1=val q FE9 := by unfold val FE FE9;omega
  have a4 : 9*val q FB-1=val q FB9 := by unfold val FB FB9;omega
  have a5 : N q/8-1=val q FN8 := by unfold N val FN8;omega
  simp only [word,Walk]
  exact ⟨by rw [a0];exact c0,pA,by rw [a1];exact c1,pC,by rw [a2];exact c2,pE,a3.symm,c3,pB,
    a4.symm,c4,a5.symm⟩

/-- The four original Below calls at the caller `N q - 12` buy the Mersenne-scale
comparison `P (N/32-1) ↔ P (N/8-1)` on the whole progression. -/
theorem four_donor {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (q : ℕ)
    (below : ∀ x,0<x → x%9=1 → EvenCoverActualParent.W x<EvenCoverActualParent.W (N q-12) →
      (P x ↔ P (9*x-1))) :
    P (N q/32-1) ↔ P (N q/8-1) :=
  walk_iff inv below (word q) _ _ (walk q)

#print axioms walk_iff
#print axioms walk_append
#print axioms walk_mono
#print axioms affine_contact
#print axioms four_donor
end CollatzConjecture.PaidDoorChain
