import Collatz.Community.Ledger.Row314B08EarlierFiveClique
import Collatz.Community.Ledger.Row314VolunteerAffineByteReplay

namespace CollatzConjecture.Row314B08OppositeHalfClique

open Axis36OddGate (Agree B U Helpers)
open Axis36ReturnPrice (buyer)
open Row314B08GateFourInterior (BuyerExclusion caller live32)
open Row314B08FiveHeads (LowerPort UpperPort lower upper val)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open ThreeHeightSixGateCertificates (Gate value)
open Row314VolunteerAffineByteReplay (replay_sound)
set_option autoImplicit false
set_option maxHeartbeats 2000000

def idx (u : ℕ) := 3+64*u
def z (u : ℕ) := 256875725+3486784401*u

private theorem live (u : ℕ) : CheapSix (caller (idx u)) := by
  rw [show idx u = 3+32*(2*u) by unfold idx; omega]
  exact live32 _

/-- Price of the whole opposite-half gate, including its first earlier index u=v. -/
theorem earlier_buyer_price (ex : BuyerExclusion) (u v : ℕ) :
    old (B (idx u)) < old (buyer v) ↔ u ≤ v := by
  rw [Row314B08GateFourInterior.buyer_price _ (live u) (ex _),
    show old (buyer v) = Row314CriticalOriginal.L * buyer v from
      Row314B08GateFourInterior.buyer_price _ (Row314B08GateFourInterior.live35 v) (ex _)]
  constructor
  · intro h
    by_contra small
    have faces : buyer v ≤ B (idx u) := by unfold buyer B idx; omega
    exact (not_lt_of_ge (Nat.mul_le_mul_left _ faces)) h
  · intro h
    exact Nat.mul_lt_mul_of_pos_left (by unfold buyer B idx; omega) Row314CriticalOriginal.lp

private theorem purchase {P : ℕ → Prop} (ex : BuyerExclusion) {u v : ℕ}
    (below : Below old P (buyer v)) (g : Gate) (mem : g ∈ Row314FootRank.b729_521)
    (phase : value g.form (idx u) % 576 = 82) (small : value g.form (idx u) < buyer v) :
    Agree P (value g.form (idx u)) := by
  have shield : Shield (value g.form (idx u)) := by
    apply Row314CarrySixShield.Shield.seed
    · apply Row314RebookedFootprints.Shield.seed
      apply Or.inl
      refine ⟨phase,Row314FootRank.b729_521,.of729_521,by decide +kernel,g,mem,?_⟩
      simp [value,Nat.add_mod]
    · refine Or.inr ⟨caller (idx u),live u,?_⟩
      exact ⟨⟨5760946,3359232⟩,Row314FootRank.b729_521,.b729_521,g,mem,idx u,rfl,rfl⟩
  exact below _ (by omega) (by omega)
    (Axis36ShortReturn.cheaper phase (Axis36ReturnPrice.buyer_mod v) shield (ex _) small)

inductive Helper | third | fifth | sixth
inductive Port | base | upperNine | upperOther | lowerRaw

def atPort (p : Port) (u : ℕ) : ℕ :=
  match p with
  | .base => z u
  | .upperNine => 9*z u-19
  | .upperOther => 9*z u-29
  | .lowerRaw => 27*z u-97

def gate : Helper → Gate
  | .third => Row314FootRank.b729_521[3]'(by decide +kernel)
  | .fifth => Row314FootRank.b729_521[5]'(by decide +kernel)
  | .sixth => Row314FootRank.b729_521[6]'(by decide +kernel)

def donor (i : Helper) (u : ℕ) := value (gate i).form (idx u)

def affordable (i : Helper) (u v : ℕ) : Prop :=
  match i with
  | .third => 81*u ≤ 2048*v+1168
  | .fifth => u ≤ 32*v+18
  | .sixth => u ≤ 4*v+2

theorem window (i : Helper) (u v : ℕ) : donor i u < buyer v ↔ affordable i u v := by
  cases i with
  | third =>
    change 8848812754+5159780352*(3+64*u) < 223732944658+130459631616*(35+64*v) ↔ 81*u ≤ 2048*v+1168
    omega
  | fifth =>
    change 6991654546+4076863488*(3+64*u) < 223732944658+130459631616*(35+64*v) ↔ u ≤ 32*v+18
    omega
  | sixth =>
    change 55933236370+32614907904*(3+64*u) < 223732944658+130459631616*(35+64*v) ↔ u ≤ 4*v+2
    omega

private theorem member (i : Helper) : gate i ∈ Row314FootRank.b729_521 := by
  cases i <;> exact List.getElem_mem (by decide +kernel)

private theorem phase (i : Helper) (u : ℕ) : donor i u % 576 = 82 := by
  cases i with
  | third => change (8848812754+5159780352*(3+64*u))%576=82; omega
  | fifth => change (6991654546+4076863488*(3+64*u))%576=82; omega
  | sixth => change (55933236370+32614907904*(3+64*u))%576=82; omega

private theorem fromWord (h a m b n u l r : ℕ) (start : l=a+m*u) (finish : r=b+n*u)
    (ok : Row314VolunteerAffineByteReplay.replay h a m = some (b,n)) : ShortcutMeets l r := by
  rw [start,finish]
  exact ⟨h,0,replay_sound h a m b n ok u⟩

def left : Helper → Port
  | .third => .base
  | .fifth => .upperNine
  | .sixth => .base

def right : Helper → Port
  | .third => .lowerRaw
  | .fifth => .upperOther
  | .sixth => .upperOther

/-- Six raw ordinary paths, two per original registered helper. -/
theorem words (i : Helper) (u : ℕ) :
    ShortcutMeets (donor i u) (atPort (left i) u) ∧
    ShortcutMeets (9*donor i u-1) (atPort (right i) u) := by
  cases i with
  | third =>
    constructor
    · apply fromWord 24 24328153810 330225942528 256875725 3486784401 u
      · change 8848812754+5159780352*(3+64*u) = 24328153810+330225942528*u
        omega
      · change 256875725+3486784401*u = 256875725+3486784401*u
        omega
      · decide +kernel
    · apply fromWord 24 218953384289 2972033482752 6935644478 94143178827 u
      · change 9*(8848812754+5159780352*(3+64*u))-1 = 218953384289+2972033482752*u
        omega
      · change 27*(256875725+3486784401*u)-97 = 6935644478+94143178827*u
        omega
      · decide +kernel
  | fifth =>
    constructor
    · apply fromWord 30 19222245010 260919263232 2311881506 31381059609 u
      · change 6991654546+4076863488*(3+64*u) = 19222245010+260919263232*u
        omega
      · change 9*(256875725+3486784401*u)-19 = 2311881506+31381059609*u
        omega
      · decide +kernel
    · apply fromWord 30 173000205089 2348273369088 2311881496 31381059609 u
      · change 9*(6991654546+4076863488*(3+64*u))-1 = 173000205089+2348273369088*u
        omega
      · change 9*(256875725+3486784401*u)-29 = 2311881496+31381059609*u
        omega
      · decide +kernel
  | sixth =>
    constructor
    · apply fromWord 33 153777960082 2087354105856 256875725 3486784401 u
      · change 55933236370+32614907904*(3+64*u) = 153777960082+2087354105856*u
        omega
      · change 256875725+3486784401*u = 256875725+3486784401*u
        omega
      · decide +kernel
    · apply fromWord 33 1384001640737 18786186952704 2311881496 31381059609 u
      · change 9*(55933236370+32614907904*(3+64*u))-1 = 1384001640737+18786186952704*u
        omega
      · change 9*(256875725+3486784401*u)-29 = 2311881496+31381059609*u
        omega
      · decide +kernel

/-- A single registered helper and its own exact face window fund this edge. -/
theorem edge (ex : BuyerExclusion) {u v : ℕ} (i : Helper) (cap : affordable i u v)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Below old P (buyer v)) :
    P (atPort (left i) u) ↔ P (atPort (right i) u) := by
  have paid := purchase (u:=u) (v:=v) ex below (gate i) (member i) (phase i u) ((window i u v).mpr cap)
  obtain ⟨l,r⟩ := words i u
  exact (l.label inv).symm.trans ((show P (donor i u) ↔ P (9*donor i u-1) from paid).trans (r.label inv))

/-- Throughout the sixth helper's price window the three physical edges connect all four heads. -/
theorem label (ex : BuyerExclusion) {u v : ℕ} (inside : u ≤ 4*v+2) (p : Port)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Below old P (buyer v)) :
    P (z u) ↔ P (atPort p u) := by
  have h3 := edge ex (u:=u) (v:=v) .third (by change 81*u ≤ 2048*v+1168; omega) inv below
  have h5 := edge ex (u:=u) (v:=v) .fifth (by change u ≤ 32*v+18; omega) inv below
  have h6 := edge ex (u:=u) (v:=v) .sixth inside inv below
  cases p with
  | base => exact Iff.rfl
  | lowerRaw => exact h3
  | upperOther => exact h6
  | upperNine => exact h6.trans h5.symm

theorem original (ex : BuyerExclusion) {u v : ℕ} (inside : u ≤ 4*v+2)
    (l : LowerPort) (h : UpperPort) (a b : Port)
    (lo : ShortcutMeets (val (lower l) v) (atPort a u))
    (hi : ShortcutMeets (val (upper h) v) (atPort b u))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Below old P (buyer v)) :
    Agree P (buyer v) := by
  obtain ⟨left,right⟩ := Row314B08EarlierFiveClique.sides ex v inv below
  have pair := (label ex inside a inv below).symm.trans (label ex inside b inv below)
  exact (left l).trans ((lo.label inv).trans (pair.trans ((hi.label inv).symm.trans (right h).symm)))

#print axioms earlier_buyer_price
#print axioms window
#print axioms edge
#print axioms words
#print axioms label
#print axioms original
end CollatzConjecture.Row314B08OppositeHalfClique
