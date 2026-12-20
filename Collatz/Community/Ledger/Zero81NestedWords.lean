import Collatz.Community.Ledger.TriplingTowerForkRoute
import Collatz.Community.Ledger.Zero81HeightThreeCells
namespace CollatzConjecture.Zero81NestedWords
open TriplingAffineRoute (Form value)
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
def residues : List ℕ := [91,379,523,667,955,1099]
def nineList : List ℕ := [1819,11035,57115,66331,93979,158491,167707,176923,241435]
def avoids (g : Form) (p r : ℕ) : Bool := g.1%(Nat.gcd g.2 p)!=r%(Nat.gcd g.2 p)
def cheap (outer g : Form) : Bool := decide (g.1%1152∈residues ∧ g.2%1152=0 ∧
    g.1<57*outer.1 ∧ g.2≤57*outer.2 ∧ avoids g 82944 11035=true ∧
    nineList.all (avoids g 248832)=true)
def endForm (x : Form) : Form := (9*x.1-1,9*x.2)
def anyCheap (parent g : Form) : Bool := cheap parent g || decide (g.1%576=244 ∧ g.2%576=0 ∧ g.1<parent.1 ∧ g.2≤parent.2)

def good (parent origin : Form) (word : List ℕ) : Bool :=
  decide (0<origin.1 ∧ follow (anyCheap parent) origin word=some (endForm origin))

theorem avoids_value {g : Form} {p r : ℕ} (ok : avoids g p r=true) (t : ℕ) :
    value g t%p≠r := by
  let d:=Nat.gcd g.2 p
  have dp : d∣p := Nat.gcd_dvd_right .. 
  have dg : d∣g.2 := Nat.gcd_dvd_left ..
  intro h
  have modg : value g t ≡ g.1 [MOD d] := by
    obtain ⟨u,e⟩:=dg
    change (g.1+g.2*t)%d=g.1%d
    rw [e,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have eq := Nat.mod_mod_of_dvd (value g t) dp
  rw [h] at eq
  exact (bne_iff_ne.mp ok) (Eq.trans (Eq.symm modg) eq.symm)

theorem bounds {outer g : Form} (pass : cheap outer g=true) (t : ℕ) :
    value g t%1152∈residues ∧ value g t<57*value outer t ∧ value g t%82944≠11035 ∧
    value g t%248832∉nineList := by
  obtain ⟨base,step,first,slope,mark,nine⟩:=of_decide_eq_true pass
  have rem : g.2*t%1152=0 := by rw [Nat.mul_mod,step];simp
  have phase : value g t%1152=g.1%1152 := by unfold value;rw [Nat.add_mod,rem];simp
  refine ⟨phase ▸ base,?_,avoids_value mark t,?_⟩
  · unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le first (Nat.mul_le_mul_right t slope)
  · intro seen
    exact avoids_value (List.all_eq_true.mp nine _ seen) t rfl

theorem useWord {parent origin : Form} {word : List ℕ} (ok : good parent origin word=true)
    {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ)
    (budget : ∀ c,0<c → c%9=1 → c%1152∈residues → c<57*value parent t →
      c%82944≠11035 → c%248832∉nineList → (P c↔P (9*c-1)))
    (height3 : ∀ c,0<c → c%9=1 → c%576=244 → c<value parent t → (P c↔P (9*c-1))) :
    P (value origin t)↔P (9*value origin t-1) := by
  obtain ⟨pos,work⟩:=of_decide_eq_true ok
  have eq : value (endForm origin) t=9*value origin t-1 := by
    unfold endForm value;dsimp;rw [Nat.mul_add,←Nat.mul_assoc];omega
  rw [←eq]
  apply walk_label inv (word:=word) (hw:=work)
  intro g gp gu hit
  rcases Bool.or_eq_true_iff.mp hit with low|other
  · obtain ⟨row,cost,mark,nine⟩:=bounds low t
    exact budget _ gp gu row cost mark nine
  · obtain ⟨row,step,base,slope⟩:=of_decide_eq_true other
    have rem : g.2*t%576=0 := by rw [Nat.mul_mod,step];simp
    apply height3 _ gp gu
    · unfold value;rw [Nat.add_mod,rem,row]
    · exact Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right t slope)
#print axioms bounds
#print axioms useWord
end CollatzConjecture.Zero81NestedWords
