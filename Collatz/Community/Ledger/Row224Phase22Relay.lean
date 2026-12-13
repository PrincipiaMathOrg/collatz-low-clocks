import Collatz.Community.Ledger.Row224Phase22SignedGain

/-! Uniform upper bounds for the common rank on an affine progression of bottom donors. -/
namespace CollatzConjecture.Row224AffineTariff

open TriplingNineStackedThree EvenCoverActualParent
open private cap_bottom low224 small_bound from Collatz.Community.Ledger.ThreeExtendedSkipRank
open private scaled224 from Collatz.Community.Ledger.ThreeLow224RankWindow
open private cleanWallet from Collatz.Community.Ledger.Row224HeightTenCriterion

/-- A different residue modulo the common divisor excludes this phase for every parameter. -/
def misses (a s m r : ℕ) : Bool := a % s.gcd m != r % s.gcd m

private theorem misses_spec {a s m r : ℕ} (yes : misses a s m r) (q : ℕ) :
    (a+s*q)%m ≠ r%m := by
  intro eqn
  have sg := Nat.gcd_dvd_left s m
  have mg := Nat.gcd_dvd_right s m
  have h := congrArg (fun z => z % s.gcd m) eqn
  simp only [Nat.mod_mod_of_dvd _ mg] at h
  have sm := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left sg q)
  rw [Nat.add_mod,sm,Nat.add_zero,Nat.mod_mod] at h
  exact (bne_iff_ne.mp yes) h

private theorem avoids_zero {a s m : ℕ} (yes : misses a s m 0) (q : ℕ) :
    ¬m∣a+s*q := fun h => misses_spec yes q ((Nat.mod_eq_zero_of_dvd h).trans (Nat.zero_mod m).symm)

private theorem phase_bound {a s m r cheap dear : ℕ} (hle : cheap ≤ dear) (q : ℕ) :
    (if (a+s*q)%m=r%m then dear else cheap) ≤ (if misses a s m r then cheap else dear) := by
  split
  · rename_i yes
    split
    · rename_i no
      exact False.elim (misses_spec no q yes)
    · exact le_rfl
  · split <;> omega

def row224 (i j : ℕ) :=
  if misses (56+72*i) (72*j) (2^19) 0 then
    (if misses i j 12 9 then 81000 else 128000)
  else 2097152000

def row303 (i j : ℕ) :=
  if misses (272+432*i) (432*j) (2^23) 0 then
    (if misses i j 8 5 then 81000 else 122000)
  else 2097152000

def row314 (i j : ℕ) :=
  if misses (46+162*i) (162*j) (2^22) 0 then
    if misses (46+162*i) (162*j) 8 4 then
      (if misses i j 4 3 then 243000 else 384000)
    else 16384000
  else 2097152000

private theorem upper_cap {b : ℕ} (bot : Bottom b) : W b ≤ 2097152000*b := by
  by_cases h : b%288=244 ∧ 2^39∣56+72*(b/288)
  · change ThreeLow224RankWindow.W 1 b ≤ _
    unfold ThreeLow224RankWindow.W
    rw [ite_eq_left h]
    exact Nat.mul_le_mul_right b (by decide : 60831 ≤ 2097152000)
  · change Row224HeightTenTernaryWallet.W b ≤ _
    rw [cleanWallet h]
    calc
      1000 * ThreeExtendedSkipRank.W b ≤ 1000 * (2097152 * b) :=
        Nat.mul_le_mul_left 1000 (cap_bottom bot)
      _ = 2097152000*b := by
        rw [←Nat.mul_assoc, show (1000:ℕ)*2097152=2097152000 by decide]

private theorem row224_spec (i j q : ℕ) :
    W (244+288*(i+j*q)) ≤ row224 i j * (244+288*(i+j*q)) := by
  unfold row224
  split
  · rename_i yes
    have low := avoids_zero yes q
    rw [show 56+72*i+72*j*q=56+72*(i+j*q) by ring] at low
    have no39 := fun (h : 2^39∣56+72*(i+j*q)) => low ((by decide : (2:ℕ)^19∣2^39).trans h)
    change ThreeLow224RankWindow.W 1 _ ≤ _
    rw [scaled224 1 _ no39,low224 _ low,residueRank_224]
    have h := phase_bound (a:=i) (s:=j) (m:=12) (r:=9) (by decide : 81000≤128000) q
    norm_num at h
    split at * <;> split at * <;> simp_all <;> omega
  · exact upper_cap (.inl (by omega))

private theorem row303_spec (i j q : ℕ) :
    W (91+144*(i+j*q)) ≤ row303 i j * (91+144*(i+j*q)) := by
  unfold row303
  split
  · rename_i yes
    have low := avoids_zero yes q
    rw [show 272+432*i+432*j*q=272+432*(i+j*q) by ring] at low
    let b := 91+144*(i+j*q)
    have form : 3*b-1=272+432*(i+j*q) := by dsimp [b]; omega
    have row : b%144=91 := by dsimp [b]; omega
    have off224 : b%288≠244 := by dsimp [b]; omega
    have off314 : b%288≠82 := by dsimp [b]; omega
    have high : ¬((¬ Bottom b) ∨
        (b%288=244 ∧ 2^19∣56+72*(b/288) ∧ ¬2^27∣56+72*(b/288)) ∨
        (b%144=91 ∧ 2^23∣3*b-1) ∨ (b%288=82 ∧ 2^22∣46+162*(b/288))) := by
      rintro (h|h|h|h)
      · exact h (.inr (.inl row))
      · exact off224 h.1
      · exact low (form ▸ h.2)
      · exact off314 h.1
    change Row224HeightTenTernaryWallet.W b ≤ _
    rw [cleanWallet (fun h => off224 h.1), ThreeExtendedSkipRank.W, ite_eq_right high,
      ite_eq_right (fun h => off314 h.1), show b=91+144*(i+j*q) from rfl, residueRank_303]
    have h := phase_bound (a:=i) (s:=j) (m:=8) (r:=5) (by decide : 81000≤122000) q
    norm_num at h
    split at * <;> split at * <;> simp_all <;> omega
  · exact upper_cap (.inr (.inl (by omega)))

private theorem row314_spec (i j q : ℕ) :
    W (82+288*(i+j*q)) ≤ row314 i j * (82+288*(i+j*q)) := by
  unfold row314
  split
  · rename_i yes
    have low := avoids_zero yes q
    rw [show 46+162*i+162*j*q=46+162*(i+j*q) by ring] at low
    let b := 82+288*(i+j*q)
    have idx : b/288=i+j*q := by dsimp [b]; omega
    have row : b%288=82 := by dsimp [b]; omega
    have off224 : b%288≠244 := by dsimp [b]; omega
    have off303 : b%144≠91 := by dsimp [b]; omega
    have bot : Bottom b := .inr (.inr row)
    change Row224HeightTenTernaryWallet.W b ≤ _
    rw [cleanWallet (fun h => off224 h.1)]
    split
    · rename_i cheap
      have noMid := misses_spec cheap q
      rw [show 46+162*i+162*j*q=46+162*(i+j*q) by ring] at noMid
      have middle : ¬(b%288=82 ∧ 4∣46+162*(b/288) ∧ ¬8∣46+162*(b/288)) := by
        rintro ⟨_, ⟨u, hu⟩, eight⟩
        rw [idx] at hu eight
        norm_num at noMid
        have v : u%2=1 := by
          by_contra! h
          have zero : u%2=0 := by omega
          apply eight
          exact ⟨u/2, by omega⟩
        exact noMid (by omega)
      have high : ¬((¬ Bottom b) ∨
          (b%288=244 ∧ 2^19∣56+72*(b/288) ∧ ¬2^27∣56+72*(b/288)) ∨
          (b%144=91 ∧ 2^23∣3*b-1) ∨ (b%288=82 ∧ 2^22∣46+162*(b/288))) := by
        rintro (h|h|h|h)
        · exact h bot
        · exact off224 h.1
        · exact off303 h.1
        · exact low (idx ▸ h.2)
      rw [ThreeExtendedSkipRank.W, ite_eq_right high, ite_eq_right middle,
        show b=82+288*(i+j*q) from rfl, residueRank_314]
      have h := phase_bound (a:=i) (s:=j) (m:=4) (r:=3) (by decide : 243000≤384000) q
      norm_num at h
      split at * <;> split at * <;> simp_all <;> omega
    · have h := small_bound bot (fun e => (off224 e).elim) (fun e => (off303 e).elim)
        (fun _ => idx.symm ▸ low)
      calc
        1000 * ThreeExtendedSkipRank.W b ≤ 1000 * (16384*b) := Nat.mul_le_mul_left 1000 h
        _ = 16384000 * (82+288*(i+j*q)) := by
          rw [←Nat.mul_assoc, show (1000:ℕ)*16384=16384000 by decide]
  · exact upper_cap (.inr (.inr (by omega)))

/-- A uniform tariff on affine progressions of bottom callers, or zero if the row is unknown. -/
def bound (c stride : ℕ) : ℕ :=
  if c%288=244 ∧ stride%288=0 then row224 (c/288) (stride/288)
  else if c%144=91 ∧ stride%144=0 then row303 (c/144) (stride/144)
  else if c%288=82 ∧ stride%288=0 then row314 (c/288) (stride/288)
  else 0

private theorem affine_form {c stride m r : ℕ} (h : c%m=r) (hs : stride%m=0) (q : ℕ) :
    c+stride*q=r+m*(c/m+stride/m*q) := by
  have center := Nat.mod_add_div c m
  have period := Nat.mod_add_div stride m
  rw [h] at center
  rw [hs,Nat.zero_add] at period
  calc
    c+stride*q = (r+m*(c/m))+(m*(stride/m))*q := by rw [center,period]
    _ = r+m*(c/m+stride/m*q) := by ring

theorem bound_spec {c stride : ℕ} (positive : 0<bound c stride) (q : ℕ) :
    W (c+stride*q) ≤ bound c stride*(c+stride*q) := by
  unfold bound
  split
  · rename_i h
    rw [affine_form h.1 h.2 q]
    exact row224_spec _ _ _
  · rename_i off224
    split
    · rename_i h
      rw [affine_form h.1 h.2 q]
      exact row303_spec _ _ _
    · rename_i off303
      split
      · rename_i h
        rw [affine_form h.1 h.2 q]
        exact row314_spec _ _ _
      · rename_i off314
        simp only [bound, ite_eq_right off224, ite_eq_right off303, ite_eq_right off314] at positive
        omega

#print axioms bound_spec
end CollatzConjecture.Row224AffineTariff

namespace CollatzConjecture.Row224AffineRelay

open Function TriplingNineStackedThree EvenCoverActualParent
open private sourcePrice from Collatz.Community.Ledger.Row224Height10SingleGate


structure Ray where
  centre : ℕ
  clock : ℕ
  factor : ℕ

def Ray.eval (a : Ray) (q : ℕ) : ℕ := a.centre+2^a.clock*a.factor*q

def Ray.upper (a : Ray) : Ray := ⟨9*a.centre-1,a.clock,9*a.factor⟩

private theorem Ray.eval_upper (a : Ray) (pos : 0<a.centre) (q : ℕ) :
    a.upper.eval q=9*a.eval q-1 := by
  unfold Ray.upper Ray.eval
  dsimp only
  rw [Nat.mul_add,show 9*(2^a.clock*a.factor*q)=2^a.clock*(9*a.factor)*q by ring]
  omega

abbrev Node := ℕ × ℕ

def Ray.node (a : Ray) : Node :=
  (shortcutStep^[a.clock] a.centre, shortcutSlope a.clock a.centre*a.factor)

def NodeValue (x : Node) (q : ℕ) : ℕ := x.1+x.2*q

private theorem along {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (j x : ℕ) : P x ↔ P (shortcutStep^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem normalize {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (a : Ray) (q : ℕ) : P (a.eval q) ↔ P (NodeValue a.node q) := by
  have h := along hp a.clock (a.eval q)
  unfold Ray.eval at h
  rw [Nat.mul_assoc,shortcutIterate_add_pow] at h
  simpa only [Ray.eval,NodeValue,Ray.node,Nat.mul_assoc] using h

structure Gate where
  centre : ℕ
  twos : ℕ
  threes : ℕ

def Gate.ray (g : Gate) : Ray := ⟨g.centre,g.twos,3^g.threes⟩

def parentRay (r a m : ℕ) : Ray := ⟨69652+73728*r,13+a,9*m⟩

theorem parent_eval (r a m q : ℕ) :
    (parentRay r a m).eval q=Row224Height10SingleGate.B (r+2^a*m*q) := by
  simp only [parentRay,Ray.eval,Row224Height10SingleGate.B,pow_add]
  ring

/-- Fee certificates must be sound at every point of the same tail. -/
def Affordable (caller : Ray) (g : Gate) : Prop :=
  ∀ q, 0<g.ray.eval q ∧ g.ray.eval q%9=1 ∧ W (g.ray.eval q)<W (caller.eval q)

def walk : List Gate → Node → Option Node
  | [], x => some x
  | g::gs, x =>
    if x=g.ray.node then walk gs g.ray.upper.node
    else if x=g.ray.upper.node then walk gs g.ray.node
    else none

def check (fee : Gate → Bool) (r a m : ℕ) (gates : List Gate) : Bool :=
  let p := parentRay r a m
  gates.all fee && decide (walk gates p.node=some p.upper.node)

private theorem walk_sound {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (caller : Ray) (fee : Gate → Bool) (feeSound : ∀ g, fee g=true → Affordable caller g)
    (q : ℕ) (below : TriplingAgreementBelowWith W P (caller.eval q))
    (gates : List Gate) (fees : gates.all fee=true)
    (start finish : Node) (route : walk gates start=some finish) :
    P (NodeValue start q) ↔ P (NodeValue finish q) := by
  induction gates generalizing start with
  | nil =>
    change some start=some finish at route
    cases Option.some.inj route
    exact Iff.rfl
  | cons g gs ih =>
    have paid := List.all_eq_true.mp fees g (by simp)
    have tail : gs.all fee=true := List.all_eq_true.mpr (fun h mem =>
      List.all_eq_true.mp fees h (List.mem_cons_of_mem g mem))
    obtain ⟨pos,unit,rank⟩ := feeSound g paid q
    have atZero := (feeSound g paid 0).1
    have centre : 0<g.ray.centre := by simpa [Ray.eval] using atZero
    have link := below _ pos unit rank
    rw [←Ray.eval_upper g.ray centre q] at link
    have nlink := (normalize hp g.ray q).symm.trans (link.trans (normalize hp g.ray.upper q))
    change (if start=g.ray.node then walk gs g.ray.upper.node
      else if start=g.ray.upper.node then walk gs g.ray.node else none)=some finish at route
    split at route
    · rename_i left
      rw [left]
      exact nlink.trans (ih tail _ route)
    · split at route
      · rename_i right
        rw [right]
        exact nlink.symm.trans (ih tail _ route)
      · contradiction

/-- One finite checked relay pays every point of the raw t-progression. -/
theorem callback {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (fee : Gate → Bool) (r a m : ℕ)
    (feeSound : ∀ g, fee g=true → Affordable (parentRay r a m) g)
    (gates : List Gate) (checked : check fee r a m gates=true)
    (q : ℕ) (below : TriplingAgreementBelowWith W P (parentRay r a m |>.eval q)) :
    P ((parentRay r a m).eval q) ↔ P (9*(parentRay r a m).eval q-1) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at checked
  let p := parentRay r a m
  have pos : 0<p.centre := by dsimp [p,parentRay]; omega
  rw [←Ray.eval_upper p pos]
  exact (normalize hp p q).trans
    ((walk_sound hp p fee feeSound q below gates checked.1 _ _ checked.2).trans
      (normalize hp p.upper q).symm)

def Ray.stride (a : Ray) : ℕ := 2^a.clock*a.factor

/-- A verified tariff bound and two linear inequalities pay an entire gate. -/
def priced (bound : ℕ → ℕ → ℕ) (r a m : ℕ) (g : Gate) : Bool :=
  let p := parentRay r a m
  let stride := g.ray.stride
  let w := bound g.centre stride
  decide (0<g.centre ∧ g.centre%9=1 ∧ 9∣stride ∧ 0<w ∧
    w*g.centre<81000*p.centre ∧ w*stride≤81000*p.stride)

theorem priced_sound (bound : ℕ → ℕ → ℕ)
    (spec : ∀ {c stride}, 0<bound c stride → ∀ q,
      W (c+stride*q) ≤ bound c stride*(c+stride*q))
    (r a m : ℕ) (g : Gate) (ok : priced bound r a m g=true) :
    Affordable (parentRay r a m) g := by
  obtain ⟨pos,unit,div,positive,fee0,fee1⟩ := of_decide_eq_true ok
  intro q
  let p := parentRay r a m
  let d := g.ray
  let w := bound g.centre d.stride
  change 0<d.eval q ∧ d.eval q%9=1 ∧ W (d.eval q)<W (p.eval q)
  have h : 81000*p.eval q≤W (p.eval q) := by
    rw [parent_eval]
    exact sourcePrice _
  refine ⟨Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _),?_,?_⟩
  · change (g.centre+d.stride*q)%9=1
    rw [Nat.add_mod,unit,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left div q)]
  · calc
      W (d.eval q) ≤ w*d.eval q := spec positive q
      _ = w*g.centre+(w*d.stride)*q := by
        change w*d.eval q=w*d.centre+(w*d.stride)*q
        unfold Ray.eval Ray.stride
        ring
      _ < 81000*p.centre+(81000*p.stride)*q :=
        Nat.add_lt_add_of_lt_of_le fee0 (Nat.mul_le_mul_right q fee1)
      _ = 81000*p.eval q := by unfold Ray.eval Ray.stride; ring
      _ ≤ W (p.eval q) := h

def checked (bound : ℕ → ℕ → ℕ) (r a m : ℕ) (gates : List Gate) : Bool :=
  check (priced bound r a m) r a m gates

theorem pay_checked {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (bound : ℕ → ℕ → ℕ)
    (spec : ∀ {c stride}, 0<bound c stride → ∀ q,
      W (c+stride*q) ≤ bound c stride*(c+stride*q))
    (r a m : ℕ) (gates : List Gate) (ok : checked bound r a m gates=true)
    (q : ℕ) (below : TriplingAgreementBelowWith W P ((parentRay r a m).eval q)) :
    P ((parentRay r a m).eval q) ↔ P (9*(parentRay r a m).eval q-1) :=
  callback hp (priced bound r a m) r a m (priced_sound bound spec r a m) gates ok q below

def witnessGates : List Gate := [⟨12049595515,29,3⟩,⟨25734829483,19,10⟩]

def witnessBound (c stride : ℕ) : ℕ :=
  if c=12049595515 ∧ stride=14495514624 then 81000
  else if c=25734829483 ∧ stride=30958682112 then 122000 else 0

theorem witness_checked : checked witnessBound 735448 15 27 witnessGates=true := by
  decide +kernel

#print axioms pay_checked
#print axioms witness_checked

end CollatzConjecture.Row224AffineRelay

namespace CollatzConjecture.Row224Phase22Relay

open TriplingNineStackedThree
open EvenCoverActualParent (W)
open Row224AffineRelay (Gate checked parentRay parent_eval pay_checked witnessGates)

structure Entry where
  residue : ℕ
  depth : ℕ
  gates : List Gate

def Entry.valid (row : Entry) : Bool :=
  checked Row224AffineTariff.bound row.residue row.depth 27 row.gates

def Entry.matches (row : Entry) (b : ℕ) : Bool :=
  (b % 73728 == 69652) &&
    ((b / 73728) % (27*2^row.depth) == row.residue)

def HitBank (rows : List Entry) (b : ℕ) : Prop :=
  rows.any (fun row => row.matches b && row.valid) = true

instance (rows : List Entry) (b : ℕ) : Decidable (HitBank rows b) :=
  inferInstanceAs (Decidable (_ = true))

private theorem pay_entry {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {row : Entry} {b : ℕ}
    (matchOk : row.matches b = true) (valid : row.valid = true)
    (below : TriplingAgreementBelowWith W P b) : P b ↔ P (9*b-1) := by
  simp only [Entry.matches, Bool.and_eq_true, beq_iff_eq] at matchOk
  obtain ⟨hb,ht⟩ := matchOk
  let q := (b/73728)/(27*2^row.depth)
  have addr : b/73728=row.residue+2^row.depth*27*q := by
    rw [← Nat.mul_comm 27 (2^row.depth)]
    have eqn := (Nat.mod_add_div (b/73728) (27*2^row.depth)).symm
    rw [ht] at eqn
    exact eqn
  have repr : (parentRay row.residue row.depth 27).eval q=b := by
    rw [parent_eval, ←addr]
    simpa only [Row224Height10SingleGate.B,hb] using (Nat.mod_add_div b 73728)
  rw [←repr] at below ⊢
  exact pay_checked hp Row224AffineTariff.bound
    (fun h j => Row224AffineTariff.bound_spec h j) row.residue row.depth 27 row.gates
    valid q below

theorem pay_bank {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {rows : List Entry} {b : ℕ} (hit : HitBank rows b)
    (below : TriplingAgreementBelowWith W P b) : P b ↔ P (9*b-1) := by
  obtain ⟨row,_,cert⟩ := List.any_eq_true.mp hit
  simp only [Bool.and_eq_true] at cert
  exact pay_entry hp cert.1 cert.2 below

def Hit (rows : List Entry) (b : ℕ) : Prop :=
  HitBank rows b ∨ Row224SignedCycleDonor.Hit b

instance (rows : List Entry) (b : ℕ) : Decidable (Hit rows b) :=
  inferInstanceAs (Decidable (HitBank rows b ∨ Row224SignedCycleDonor.Hit b))

theorem pay {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {rows : List Entry} {b : ℕ} (hit : Hit rows b)
    (below : TriplingAgreementBelowWith W P b) : P b ↔ P (9*b-1) := by
  rcases hit with bank | donor
  · exact pay_bank hp bank below
  · exact Row224SignedCycleDonor.pay hp donor below

theorem collatz_iff_remaining (depth cutoff : ℕ) (rows : List Entry) :
    (∀ n, 0<n → ReachesOne n) ↔
      Row224LearnedIndependentCriterion.Remaining depth cutoff (Hit rows) ReachesOne := by
  apply Row224LearnedIndependentCriterion.collatz_iff_remaining
  intro k h below
  have inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact pay inv h below

def witness : Entry := ⟨735448,15,witnessGates⟩

theorem witness_valid : witness.valid = true := by decide +kernel

theorem witness_hit (s : ℕ) :
    HitBank [witness] (Row224HeightTenNextCofinal.parent s) := by
  obtain ⟨t,b,phase⟩ := Row224HeightTenNextCofinal.affine_donor_phase s
  have raw : (69652+73728*t)%73728=69652 := by omega
  have div : (69652+73728*t)/73728=t := by omega
  apply List.any_eq_true.mpr
  refine ⟨witness, by simp, ?_⟩
  simp only [Bool.and_eq_true, witness_valid, and_true, Entry.matches, beq_iff_eq]
  rw [b, raw, div]
  exact ⟨rfl,phase⟩

#print axioms collatz_iff_remaining
#print axioms witness_valid
#print axioms witness_hit

end CollatzConjecture.Row224Phase22Relay
