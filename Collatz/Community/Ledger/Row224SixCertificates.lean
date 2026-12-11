import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

/-!
Certificate checker for row-224 height-six callers `2836+4608*t`.

A leaf is a residue class of `t` together with a chain of helper gates joining the label of the
caller to the label of its tripling partner.  Every helper is an unraised cheap caller of row 224
at another open height, or of row 314, so that the four-level rank can pay for it.
-/
namespace CollatzConjecture.Row224SixCertificates
open Function TriplingNineStackedThree
open ThreeCompanionSevenRank (Cheap7)
open ThreeHeightSixGateCertificates
open private mod_val avoids_at endpoints_labels
  from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 20000
set_option maxHeartbeats 2300000

/-- The helper rows a height-six caller of row 224 may buy. -/
def Other (c : ℕ) : Prop := (c%288=244 ∧ c%4608≠2836) ∨ c%288=82

def Mine (f : Form) : Prop :=
  (f.constant%288=244 ∧ f.slope%288=0 ∧ Avoids f.constant f.slope 4608 2836) ∨
  (f.constant%288=82 ∧ f.slope%288=0)

instance (f : Form) : Decidable (Mine f) := by
  unfold Mine
  infer_instance

theorem mine_at {f : Form} (mine : Mine f) (k : ℕ) : Other (value f k) := by
  rcases mine with ⟨start,stride,a⟩|⟨start,stride⟩
  · exact Or.inl ⟨mod_val f k _ _ start stride, avoids_at a k⟩
  · exact Or.inr (mod_val f k _ _ start stride)

abbrev Buy (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ c, Cheap7 c → Other c → 0<c → c%9=1 → c≤2^34*b → (P c ↔ P (9*c-1))

def GateOk (source : Form) (g : Gate) : Prop := g.Valid source ∧ Mine g.form

instance (source : Form) (g : Gate) : Decidable (GateOk source g) := by
  unfold GateOk
  infer_instance

private theorem gate_sound {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {g : Gate} (ok : GateOk source g) (k : ℕ)
    (buy : Buy P (value source k)) :
    P (value g.entry k) ↔ P (value g.exit k) := by
  obtain ⟨⟨pos,precise,safe,base,step⟩,mine⟩:=ok
  obtain ⟨cheap,_,unit⟩:=safe_at safe k
  have bound : value g.form k≤2^34*value source k := calc
    _ ≤ 2^34*source.constant+(2^34*source.slope)*k :=
      Nat.add_le_add base (Nat.mul_le_mul_right k step)
    _ = _ := by unfold value;ring
  have pay := buy (value g.form k) cheap (mine_at mine k) (by unfold value;omega) unit bound
  obtain ⟨low,high⟩:=endpoints_labels inv (k:=k) pos precise
  have same := low.symm.trans (pay.trans high)
  cases h : g.backwards
  · simpa [Gate.entry,Gate.exit,h] using same
  · simpa [Gate.entry,Gate.exit,h] using same.symm

private theorem path_sound {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {source : Form} {gs : List Gate} {x y : Form}
    (safe : gs.all (fun g => decide (GateOk source g))=true) (path : connects x gs y=true)
    (k : ℕ) (buy : Buy P (value source k)) :
    P (value x k) ↔ P (value y k) := by
  induction gs generalizing x with
  | nil =>
    have same : x=y := of_decide_eq_true path
    rw [same]
  | cons g gs ih =>
    obtain ⟨first,rest⟩:=Bool.and_eq_true_iff.mp safe
    obtain ⟨e,next⟩:=Bool.and_eq_true_iff.mp path
    have eq : x=g.entry := of_decide_eq_true e
    rw [eq]
    exact (gate_sound inv (of_decide_eq_true first) k buy).trans (ih rest next)

structure Leaf where
  seed : ℕ
  period : ℕ
  clocks : ℕ
  gates : List Gate

def Leaf.source (l : Leaf) : Form := ⟨2836+4608*l.seed,4608*l.period⟩

def Leaf.Valid (l : Leaf) : Prop :=
  2^l.clocks∣l.source.slope ∧
  (l.gates.all fun g => decide (GateOk l.source g))=true ∧
  connects (endpoint l.source l.clocks) l.gates (endpoint (upper l.source) l.clocks)=true

instance (l : Leaf) : Decidable (l.Valid) := by
  unfold Leaf.Valid
  infer_instance

/-- A valid leaf pays every row-224 height-six caller `2836+4608*(seed+period*k)`. -/
theorem Leaf.sound {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {l : Leaf} (valid : l.Valid) (k : ℕ) (buy : Buy P (value l.source k)) :
    P (value l.source k) ↔ P (9*value l.source k-1) := by
  obtain ⟨precise,checked,path⟩:=valid
  obtain ⟨left,right⟩:=endpoints_labels inv (k:=k)
    (show 0<l.source.constant by change 0<2836+4608*l.seed;omega) precise
  exact left.trans ((path_sound inv checked path k buy).trans right.symm)

theorem Leaf.pays {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {l : Leaf} (valid : l.Valid) (k : ℕ)
    (buy : Buy P (2836+4608*(l.seed+l.period*k))) :
    P (2836+4608*(l.seed+l.period*k)) ↔ P (9*(2836+4608*(l.seed+l.period*k))-1) := by
  have shape : value l.source k = 2836+4608*(l.seed+l.period*k) := by
    unfold value Leaf.source
    ring
  have h := Leaf.sound inv valid k (by rw [shape]; exact buy)
  rwa [shape] at h

#print axioms mine_at
#print axioms Leaf.sound
#print axioms Leaf.pays
end CollatzConjecture.Row224SixCertificates
