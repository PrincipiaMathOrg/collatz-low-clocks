import Collatz.Community.Ledger.PhysicalBinaryWindow
import Collatz.Community.Ledger.SparsePhysicalBinary
import Collatz.Community.Ledger.SparseBinaryDiagonal
import Collatz.Community.Ledger.OriginalSparseTowerZero
import Collatz.Community.Ledger.ThreeRowsTowerZero
import Collatz.Community.Ledger.NativeBottom1024
import Collatz.Community.Ledger.ThreeOriginalPrices

/-!
# One adjacent-tower comparison at the two original ranks

For odd w, the open comparison joins the tower at grade s+2 to the tower
at grade s+3 on the same cofactor. Its binary price is u=2^s*w. The
physical certificate supplies exact caps for each of the four full rows.
Original Below pays the low end of the interval. An earlier genuinely sparse
deep parent also pays its own named edge at every later sparse parent.

The test confined to the historic sparse residual is equivalent to Collatz.
The test on the original Three bottom rows is independently equivalent to
Collatz. No sparse or Three callback is asserted unconditionally here.
-/

namespace CollatzConjecture.PhysicalBinaryRank

open TriplingOneFamilySparseRequests (Q)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyChainEndToEnd (V)
open PhysicalBinaryWindow (Edge Window)
open private F evenEdge freeJump swapFactors from Collatz.Community.Ledger.DeepTowerBinaryBudget

/-- The two tower grades differ by one and have the same odd cofactor. -/
def Tower (P : ℕ → Prop) (s w : ℕ) : Prop :=
  P (3^(s+2)*w-1) ↔ P (3^(s+3)*w-1)

/-- Only crests of residue one require comparison. The binary price is
recorded before exchanging the twos in its index for threes. -/
def TowerWindow (P : ℕ → Prop) (den cap : ℕ) (covered : ℕ → Prop) : Prop :=
  ∀ s w : ℕ, Odd w → (3^s*w)%4=1 → den*(2^s*w)≤cap → ¬covered (2^s*w) → Tower P s w

/-- A strictly earlier member of original S whose individual binary
comparison is available from its own Below. -/
def EarlierDeep (B u : ℕ) : Prop :=
  ∃ k d w : ℕ, u=5+72*k ∧ 10+144*k<B ∧ S (10+144*k) ∧ 77≤d ∧ 0<w ∧
    243*k+17=2^d*w

def sparseCovered (B u : ℕ) : Prop := 196609*(8*u-1)≤B ∨ EarlierDeep B u
def threeCovered (B u : ℕ) : Prop := 1024*(8*u-1)<B

def threeDen (B : ℕ) : ℕ := if B%144=91 then 1 else if B%288=244 then 4 else 2
def threeCap (B : ℕ) : ℕ := if B%144=91 then 2*B else B

/-- The original sparse Below, Residual4 and strict affordability all refer
to this one physical parent B. -/
def SparseTest : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0<B → S B → Residual4 B →
    TriplingAgreementBelowWith V P B → TowerWindow P 2 B (sparseCovered B)

/-- The identical tower comparison at the native Three Below, on entire rows
224, 303 and 314 including their walled heights. The binary caps are
B/4, 2B and B/2, respectively. -/
def ThreeTest : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, TriplingNineStackedThree.Bottom B →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
      TowerWindow P (threeDen B) (threeCap B) (threeCovered B)

variable {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

theorem edge_iff_tower {u s w : ℕ} (wp : 0<w) (form : u=2^s*w) :
    Edge P u ↔ Tower P s w := by
  have lo : F P (4*u) ↔ F P (3^(s+2)*w) := by
    rw [form,show 4*(2^s*w)=2^(s+2)*w by ring]
    exact swapFactors hp (s+2) w wp
  have hi : F P (8*u) ↔ F P (3^(s+3)*w) := by
    rw [form,show 8*(2^s*w)=2^(s+3)*w by ring]
    exact swapFactors hp (s+3) w wp
  exact iff_congr lo hi

private theorem easy {s w : ℕ} (near : (3^s*w)%4=3) : Tower P s w := by
  have first : 3^(s+2)*w=9*(3^s*w) := by ring
  have last : 3^(s+3)*w=3*(3^(s+2)*w) := by ring
  have cheap := freeJump (P:=P) hp (x:=3^(s+2)*w) (by rw [first]; omega)
  simpa only [Tower,F,last] using cheap

private theorem fill {d cap : ℕ} {covered : ℕ→Prop}
    (paid : ∀ u, 0<u → covered u → Edge P u) (test : TowerWindow P d cap covered) :
    Window P d cap := by
  classical
  intro u pu bound
  by_cases already : covered u
  · exact paid u pu already
  obtain ⟨s,w,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd pu.ne'
  have wp : 0<w := by obtain ⟨j,hj⟩ := odd; omega
  apply (edge_iff_tower hp wp form).mpr
  by_cases near : (3^s*w)%4=1
  · exact test s w odd near (by rwa [←form]) (by rwa [←form])
  · have o3 : Odd ((3:ℕ)^s*w) := (Odd.pow (by decide : Odd (3:ℕ))).mul odd
    have par := Nat.odd_iff.mp o3
    exact easy hp (by omega)

/-- Below at B literally pays the smaller sparse parent's original Q and
all queries in its Below. Its named binary edge is consequently settled. -/
theorem earlier_deep_paid {B u : ℕ} (hit : S B)
    (below : TriplingAgreementBelowWith V P B) (old : EarlierDeep B u) : Edge P u := by
  obtain ⟨k,d,w,eu,lt,prior,deep,wp,form⟩ := old
  have rB : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse hit
  have rC : V (10+144*k)=10+144*k := TriplingOneFamilySparseRequests.rank_at_sparse prior
  have cost : V (10+144*k)<V B := by rwa [rC,rB]
  have smaller : TriplingAgreementBelowWith V P (10+144*k) :=
    fun c pc mod cheap => below c pc mod (cheap.trans cost)
  have gate : Q P (10+144*k) := below _ (by omega) (by omega) cost
  rw [eu]
  exact (SparsePhysicalBinary.deep_iff_edge hp deep wp form prior smaller).mp gate

private theorem sparse_paid {B u : ℕ} (sB : S B)
    (below : TriplingAgreementBelowWith V P B) (up : 0<u) (covered : sparseCovered B u) :
    Edge P u := by
  rcases covered with cash|prior
  · exact (OneFamilyStepBridge.labels_of_sparse_below hp sB below (by omega : 0<4*u-1)
          (by omega)).trans
        (OneFamilyStepBridge.labels_of_sparse_below hp sB below (by omega : 0<8*u-1) cash).symm
  · exact earlier_deep_paid hp sB below prior

private theorem three_paid {B u : ℕ} (bottom : TriplingNineStackedThree.Bottom B)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P B)
    (up : 0<u) (known : threeCovered B u) : Edge P u := by
  have price := ThreeOriginalPrices.rank_bottom B bottom
  change 1024*(8*u-1)<B at known
  exact (NativeBottom1024.native_interval hp below (by omega : 0<4*u-1) (by omega)).trans
    (NativeBottom1024.native_interval hp below (by omega : 0<8*u-1) (by omega)).symm

omit hp in
theorem sparse_step (test : SparseTest) : OneFamilyResidual.StepOn Residual4 := by
  intro P hp B pos hit r4 below
  have bank := fill hp (fun _ up h => sparse_paid hp hit below up h) (test P hp B pos hit r4 below)
  have form := TriplingSparsePivotWallet.sparse_index hit
  change B=10+144*(B/144) at form
  rw [form] at bank ⊢
  exact PhysicalBinaryWindow.row214 hp (B/144) bank

private theorem bottom_of_bank {B : ℕ} (bottom : TriplingNineStackedThree.Bottom B)
    (bank : Window P (threeDen B) (threeCap B)) : Q P B := by
  rcases bottom with r|r|r
  · let k := B/288
    have e : B=244+288*k := by dsimp [k]; omega
    have nr : B%144≠91 := by omega
    simp only [threeDen,threeCap,ite_eq_right nr,ite_eq_left r] at bank
    rw [e] at bank ⊢
    exact PhysicalBinaryWindow.row224 hp k bank
  · let k := B/144
    have e : B=91+144*k := by dsimp [k]; omega
    simp only [threeDen,threeCap,ite_eq_left r] at bank
    rw [e] at bank ⊢
    exact PhysicalBinaryWindow.row303 hp k bank
  · let k := B/288
    have e : B=82+288*k := by dsimp [k]; omega
    have nr : B%144≠91 := by omega
    have nr' : B%288≠244 := by omega
    simp only [threeDen,threeCap,ite_eq_right nr,ite_eq_right nr'] at bank
    rw [e] at bank ⊢
    exact PhysicalBinaryWindow.row314 hp k bank

omit hp in
theorem bottom_callbacks (test : ThreeTest) : ThreeRowsTowerZero.BottomCallbacks := by
  intro P hp B _ _ _ bottom below
  exact bottom_of_bank hp bottom
    (fill hp (fun _ up h => three_paid hp bottom below up h) (test P hp B bottom below))

omit hp in
private theorem of_convergence (all : ∀ n, 0<n → ReachesOne n) {P : ℕ→Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {d cap : ℕ} {known : ℕ→Prop} :
    TowerWindow P d cap known := by
  intro s w odd _ _ _
  have wp : 0<w := by obtain ⟨j,eq⟩ := odd; omega
  have label (x : ℕ) (px : 0<x) : P x ↔ P 1 := by
    obtain ⟨j,arrive⟩ := (reachesOne_iff_shortcut x).mp (all x px)
    simpa only [arrive] using OneFamilyChainEndToEnd.label_iterate inv j x
  have base : 0<3^s*w := Nat.mul_pos (Nat.pow_pos (by decide)) wp
  have low : 3^(s+2)*w=9*(3^s*w) := by ring
  have high : 3^(s+3)*w=27*(3^s*w) := by ring
  exact (label _ (by rw [low]; omega)).trans (label _ (by rw [high]; omega)).symm

omit hp in
theorem collatz_iff_sparse_test : (∀ n, 0<n → ReachesOne n) ↔ SparseTest :=
  ⟨fun all _ inv _ _ _ _ _ => of_convergence all inv,
   fun test => TriplingFullHorizonResidual.r4_iff_collatz.mpr (sparse_step test)⟩

omit hp in
theorem collatz_iff_three_test : (∀ n, 0<n → ReachesOne n) ↔ ThreeTest :=
  ⟨fun all _ inv _ _ _ => of_convergence all inv,
   fun test => TriplingNineStackedThree.collatz_of ((bottom_callbacks test)
      ReachesOne OneFamilyChainEndToEnd.reachesOne_shortcut_invariant)⟩

/-- The sibling of the named edge has an ordinary representative cheap
enough to be settled entirely by strictly smaller binary indices. -/
def SiblingReturn (k : ℕ) : Prop :=
  ∃ j : ℕ, 8*(shortcutStep^[j] (243*k+17)+1)<9*(5+72*k)

/-- A genuinely earlier sparse parent that can relay its own Q along an
ordinary return. The return has no fixed time bound. -/
def EarlierReturn (B u : ℕ) : Prop :=
  ∃ k, u=5+72*k ∧ 10+144*k<B ∧ S (10+144*k) ∧ SiblingReturn k

omit hp in
/-- Every k congruent to one modulo four returns after two halvings.
This is a statement on physical indices, independent of sparse membership. -/
theorem quarter_returns (k : ℕ) (phase : k%4=1) : SiblingReturn k := by
  let w := (243*k+17)/4
  have row : 243*k+17=2^2*w := by dsimp [w]; omega
  refine ⟨2,?_⟩
  rw [row,SecondaryComparisonForms.halvings]
  dsimp [w]
  omega

private theorem paid_from_smaller {u n : ℕ} (pn : 0<n) (price : 8*(n+1)<9*u)
    (smaller : ∀ z, 0<z → z<u → Edge P z) : P n ↔ P 1 :=
  PhysicalBinaryWindow.labels_through hp n (fun z p fee => smaller z p (by omega)) n pn le_rfl

omit hp in
private theorem iterate_positive (j n : ℕ) (pn : 0<n) : 0<shortcutStep^[j] n := by
  induction j with
  | zero => exact pn
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    change 0<(if Even (shortcutStep^[j] n) then (shortcutStep^[j] n)/2
      else (3*(shortcutStep^[j] n)+1)/2)
    split
    · rename_i e
      have h := Nat.even_iff.mp e
      omega
    · omega

/-- Under strictly smaller two-way binary comparisons, a returning
physical parent's Q is precisely its named binary edge, including at
shallow primary depth. No rank premise is needed for this identity. -/
theorem diagonal_of_return (k : ℕ) (ret : SiblingReturn k)
    (smaller : ∀ z, 0<z → z<5+72*k → Edge P z) :
    Q P (10+144*k) ↔ Edge P (5+72*k) := by
  obtain ⟨j,jprice⟩ := ret
  have lo := paid_from_smaller hp (show 0<2+27*k by omega) (by omega) smaller
  have hi := paid_from_smaller hp (iterate_positive j (243*k+17) (by omega)) jprice smaller
  have trace := OneFamilyChainEndToEnd.label_iterate hp j (243*k+17)
  apply (SparsePhysicalBinary.comparison_triangle hp k).mp
  change P (2+27*k) ↔ P (9*(2+27*k)-1)
  rw [show 9*(2+27*k)-1=243*k+17 by omega]
  exact lo.trans (trace.trans hi).symm

private theorem earlier_return_edge {B u : ℕ} (hit : S B)
    (below : TriplingAgreementBelowWith V P B) (r : EarlierReturn B u)
    (smaller : ∀ z, 0<z → z<u → Edge P z) : Edge P u := by
  obtain ⟨k,eu,lt,prior,ret⟩ := r
  have rB : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse hit
  have rC : V (10+144*k)=10+144*k := TriplingOneFamilySparseRequests.rank_at_sparse prior
  have gate : Q P (10+144*k) := below _ (by omega) (by omega) (by rwa [rC,rB])
  rw [eu] at smaller ⊢
  exact (diagonal_of_return hp k ret smaller).mp gate

/-- The sparse test after removing every earlier returning physical center.
The current parent may still need its own edge at exactly B/2. -/
def SparseRelayTest : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0<B → S B → Residual4 B →
    TriplingAgreementBelowWith V P B →
      TowerWindow P 2 B (fun u => sparseCovered B u ∨ EarlierReturn B u)

omit hp in
theorem sparse_test_of_relays (test : SparseRelayTest) : SparseTest := by
  classical
  intro P hp B pos hit r4 below
  have openTest := test P hp B pos hit r4 below
  have all (u : ℕ) (up : 0<u) (cap : 2*u≤B) : Edge P u := by
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      by_cases covered : sparseCovered B u
      · exact sparse_paid hp hit below up covered
      by_cases relay : EarlierReturn B u
      · exact earlier_return_edge hp hit below relay
          (fun z zp zu => ih z zu zp (by omega))
      obtain ⟨s,w,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd up.ne'
      have wp : 0<w := by obtain ⟨j,eq⟩ := odd; omega
      apply (edge_iff_tower hp wp form).mpr
      by_cases near : (3^s*w)%4=1
      · exact openTest s w odd near (by rwa [←form]) (by rw [←form]; tauto)
      · have o3 : Odd ((3:ℕ)^s*w) := (Odd.pow (by decide : Odd (3:ℕ))).mul odd
        have par := Nat.odd_iff.mp o3
        exact easy hp (by omega)
  intro s w odd _ cap _
  have wp : 0<w := by obtain ⟨j,eq⟩ := odd; omega
  exact (edge_iff_tower hp wp rfl).mp (all _ (Nat.mul_pos (Nat.pow_pos (by decide)) wp) cap)

omit hp in
theorem collatz_iff_sparse_relay_test : (∀ n, 0<n → ReachesOne n) ↔ SparseRelayTest :=
  ⟨fun all _ inv _ _ _ _ _ => of_convergence all inv,
   fun test => collatz_iff_sparse_test.mpr (sparse_test_of_relays test)⟩

/-- At a physical sparse index the label comparison at twice the index and
the binary edge at the index can replace one another once smaller binary
indices have been settled. This applies at every primary depth. -/
theorem physical_substitution {u : ℕ} (profile : u%72=5) (smaller : SparseBinaryDiagonal.Earlier P u) :
    Q P (2*u) ↔ Edge P u := by
  let k:=u/72
  have wallet : SparsePhysicalBinary.wallet k=u := by unfold SparsePhysicalBinary.wallet; dsimp [k]; omega
  have physical : SparsePhysicalBinary.parent k=2*u := by unfold SparsePhysicalBinary.parent; dsimp [k]; omega
  have eq := SparseBinaryDiagonal.physical_iff_edge hp k (wallet.symm ▸ smaller)
  rwa [physical,wallet] at eq

omit hp in
private theorem profile_of_double {u : ℕ} (hit : S (2*u)) : u%72=5 := by
  have form := TriplingSparsePivotWallet.sparse_index hit
  change 2*u=10+144*(2*u/144) at form
  omega

/-- At every finite cutoff, any selected subset of the physical index
progression can be replaced by its original parent comparisons. -/
theorem prefix_substitution (N : ℕ) (selected : ℕ→Prop) (domain : ∀ u, selected u → u%72=5) :
    (∀ u, 0<u → u≤N → Edge P u) ↔
      (∀ u, 0<u → u≤N → ¬selected u → Edge P u) ∧
      (∀ u, 0<u → u≤N → selected u → Q P (2*u)) := by
  constructor
  · intro all
    refine ⟨fun u p cap _ => all u p cap,?_⟩
    intro u p cap pick
    exact (physical_substitution hp (domain u pick)
      (fun z zp zu => all z zp (by omega))).mpr (all u p cap)
  · rintro ⟨off,on⟩ u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro p cap
      by_cases pick : selected u
      · exact (physical_substitution hp (domain u pick)
          (fun z zp zu => ih z zu zp (by omega))).mp (on u p cap pick)
      · exact off u p cap pick

/-- No strictly earlier sparse parent needs its named binary edge as an
additional input. Each such Q is already in the current original Below;
the 25-leaf diagonal recovers its binary edge by induction on the index. -/
def EarlierSparse (B u : ℕ) : Prop := S (2*u) ∧ 2*u<B

def SparseIndexTest : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0<B → S B → Residual4 B →
    TriplingAgreementBelowWith V P B →
      TowerWindow P 2 B (fun u => 196609*(8*u-1)≤B ∨ EarlierSparse B u)

omit hp in
theorem sparse_step_of_index_test (test : SparseIndexTest) : OneFamilyResidual.StepOn Residual4 := by
  classical
  intro P hp B pos hit r4 below
  have capped := test P hp B pos hit r4 below
  have bank : Window P 2 B := by
    intro u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro up cap
      by_cases cash : 196609*(8*u-1)≤B
      · exact sparse_paid hp hit below up (Or.inl cash)
      by_cases earlier : EarlierSparse B u
      · obtain ⟨live,lt⟩ := earlier
        have pc : V (2*u)=2*u := TriplingOneFamilySparseRequests.rank_at_sparse live
        have pB : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse hit
        have physical := profile_of_double live
        have prior : Q P (2*u) := below _ (by omega) (by omega) (by rwa [pc,pB])
        exact (physical_substitution hp physical (fun z zp zu => ih z zu zp (by omega))).mp prior
      obtain ⟨s,w,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd up.ne'
      have wp : 0<w := by obtain ⟨j,eq⟩ := odd; omega
      apply (edge_iff_tower hp wp form).mpr
      by_cases near : (3^s*w)%4=1
      · exact capped s w odd near (by rwa [←form]) (by rw [←form]; tauto)
      · have o3 : Odd ((3:ℕ)^s*w) := (Odd.pow (by decide : Odd (3:ℕ))).mul odd
        have par := Nat.odd_iff.mp o3
        exact easy hp (by omega)
  have form := TriplingSparsePivotWallet.sparse_index hit
  change B=10+144*(B/144) at form
  rw [form] at bank ⊢
  exact PhysicalBinaryWindow.row214 hp (B/144) bank

omit hp in
theorem collatz_iff_sparse_index_test : (∀ n, 0<n → ReachesOne n) ↔ SparseIndexTest :=
  ⟨fun all _ inv _ _ _ _ _ => of_convergence all inv,
   fun test => TriplingFullHorizonResidual.r4_iff_collatz.mpr (sparse_step_of_index_test test)⟩

def FirstEdge (P : ℕ→Prop) (u : ℕ) : Prop :=
  0<u ∧ ¬Edge P u ∧ SparseBinaryDiagonal.Earlier P u

def FirstSparseGate (P : ℕ→Prop) (B : ℕ) : Prop :=
  0<B ∧ S B ∧ ¬Q P B ∧ ∀ C, 0<C → S C → C<B → Q P C

/-- A hypothetical first binary failure and the first sparse failure are
bracketed at their actual indices. Equality at twice the binary index
occurs exactly when that double belongs to original S. -/
theorem first_failure_bracket {u : ℕ} (first : FirstEdge P u) :
    ∃ B, FirstSparseGate P B ∧ Residual4 B ∧ 2*u≤B ∧ B<196609*(8*u-1) ∧
      (B=2*u ↔ S (2*u)) := by
  classical
  obtain ⟨up,fail,smaller⟩ := first
  have source : ∃ n, 0<n ∧ n≤8*u-1 ∧ ¬(P n ↔ P 1) := by
    by_cases lo : P (4*u-1) ↔ P 1
    · exact ⟨8*u-1,by omega,le_rfl,fun hi => fail (lo.trans hi.symm)⟩
    · exact ⟨4*u-1,by omega,by omega,lo⟩
  obtain ⟨n,np,cap,bad⟩ := source
  obtain ⟨B,bp,hit,_,lt,miss,prior⟩ := OriginalSparseComponentSeparation.first_separation hp np bad
  have below := OriginalSparseComponentSeparation.below_of_earlier_labels hp hit prior
  have r4 : Residual4 B := by
    by_contra off
    exact miss (TriplingFullHorizonResidual.outside_r4_step P hp B bp hit off below)
  have upper := lt.trans_le (Nat.mul_le_mul_left 196609 cap)
  have lower : 2*u≤B := by
    by_contra! early
    apply miss
    have form := TriplingSparsePivotWallet.sparse_index hit
    change B=10+144*(B/144) at form
    rw [form]
    apply PhysicalBinaryWindow.row214 hp
    intro z zp fee
    exact smaller z zp (by omega)
  refine ⟨B,⟨bp,hit,miss,prior⟩,r4,lower,upper,?_⟩
  constructor
  · rintro rfl
    exact hit
  · intro eligible
    by_contra different
    have q := prior _ (by omega) eligible (by omega)
    exact fail ((physical_substitution hp (profile_of_double eligible) smaller).mp q)

/-- Exchanging a common three for a two gives the identical binary
comparison at a strictly smaller index. -/
theorem triple_index {z : ℕ} (zp : 0<z) : Edge P (3*z) ↔ Edge P (2*z) := by
  have lo : F P (4*(2*z)) ↔ F P (4*(3*z)) := by
    apply evenEdge
    · exact hp
    · omega
    · omega
  have hi : F P (8*(2*z)) ↔ F P (8*(3*z)) := by
    apply evenEdge
    · exact hp
    · omega
    · omega
  exact iff_congr lo.symm hi.symm

/-- Every comparison can use an odd cofactor prime to three. The remaining
start has the same two tower endpoints and no larger binary price. -/
theorem canonical_index (u : ℕ) (up : 0<u) :
    ∃ s w : ℕ, Odd w ∧ w%3≠0 ∧ 2^s*w≤u ∧ (Edge P u ↔ Tower P s w) := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    by_cases div : 3 ∣ u
    · obtain ⟨z,ez⟩ := div
      have zp : 0<z := by omega
      obtain ⟨s,w,ow,unit,le,eq⟩ := ih (2*z) (by omega) (by omega)
      exact ⟨s,w,ow,unit,by omega,by rw [ez]; exact (triple_index hp zp).trans eq⟩
    · obtain ⟨s,w,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd up.ne'
      have wp : 0<w := by obtain ⟨j,eq⟩ := odd; omega
      have unit : w%3≠0 := by
        intro r
        have w3 := Nat.dvd_of_mod_eq_zero r
        apply div
        rw [form]
        exact dvd_mul_of_dvd_right w3 (2^s)
      exact ⟨s,w,odd,unit,form.symm.le,edge_iff_tower hp wp form⟩

/-- The binary price, odd cofactor and grade of a first failing edge
already belong to the nonfree ternary-unit family. -/
theorem first_edge_canonical {u : ℕ} (h : FirstEdge P u) :
    u%3≠0 ∧ ∃ s w, u=2^s*w ∧ Odd w ∧ w%3≠0 ∧ (3^s*w)%4=1 ∧ ¬Tower P s w := by
  obtain ⟨up,fail,smaller⟩ := h
  have unit : u%3≠0 := by
    intro eq
    obtain ⟨z,ez⟩ := Nat.dvd_of_mod_eq_zero eq
    have zp : 0<z := by omega
    rw [ez] at fail
    exact fail ((triple_index hp zp).mpr (smaller _ (by omega) (by omega)))
  obtain ⟨s,w,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd up.ne'
  have wp : 0<w := by obtain ⟨j,eq⟩ := odd; omega
  have wu : w%3≠0 := by
    intro r
    have d : 3∣u := by rw [form]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero r) (2^s)
    exact unit (Nat.mod_eq_zero_of_dvd d)
  have bad : ¬Tower P s w := fun t => fail ((edge_iff_tower hp wp form).mpr t)
  have parity := Nat.odd_iff.mp ((Odd.pow (n:=s) (by decide : Odd (3:ℕ))).mul odd)
  exact ⟨unit,s,w,form,odd,wu,by by_contra neg; exact bad (easy hp (by omega)),bad⟩

/-- The canonical paid window asks only about odd cofactors prime to three
at nonfree crests. Each call still carries its actual physical cutoff. -/
def UnitWindow (P : ℕ→Prop) (den cap : ℕ) (covered : ℕ→Prop) : Prop :=
  ∀ s w : ℕ, Odd w → w%3≠0 → (3^s*w)%4=1 → den*(2^s*w)≤cap →
    ¬covered (2^s*w) → Tower P s w

private theorem fill_units {d cap : ℕ} {covered : ℕ→Prop}
    (recover : ∀ u, 0<u → d*u≤cap → covered u → SparseBinaryDiagonal.Earlier P u → Edge P u)
    (test : UnitWindow P d cap covered) : Window P d cap := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro pu fee
    have small : SparseBinaryDiagonal.Earlier P u := fun z zp zu =>
      ih z zu zp ((Nat.mul_le_mul_left d zu.le).trans fee)
    by_contra fail
    by_cases settled : covered u
    · exact fail (recover u pu fee settled small)
    obtain ⟨_,s,w,form,ow,wu,near,bad⟩ := first_edge_canonical hp ⟨pu,fail,small⟩
    exact bad (test s w ow wu near (by rwa [←form]) (by rwa [←form]))

/-- Under the literal sparse rank, all earlier sparse physical centers are
eliminated and the remaining tower cofactor is a 3-unit. -/
def SparseUnitTest : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0<B → S B → Residual4 B →
    TriplingAgreementBelowWith V P B →
      UnitWindow P 2 B (fun u => 196609*(8*u-1)≤B ∨ EarlierSparse B u)

/-- The corresponding test for the original Three callback uses the same
odd ternary-unit domain, its own prices, and its own original Below. -/
def ThreeUnitTest : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, TriplingNineStackedThree.Bottom B →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
      UnitWindow P (threeDen B) (threeCap B) (threeCovered B)

omit hp in
theorem collatz_iff_sparse_units : (∀ n, 0<n → ReachesOne n) ↔ SparseUnitTest := by
  constructor
  · intro c P inv B pos live r4 below s w odd _ near fee fresh
    exact collatz_iff_sparse_index_test.mp c P inv B pos live r4 below s w odd near fee fresh
  · intro test
    apply collatz_iff_sparse_index_test.mpr
    intro P inv B pos live r4 below s w odd _ fee _
    have recover (u : ℕ) (pu : 0<u) (_ : 2*u≤B)
        (known : 196609*(8*u-1)≤B ∨ EarlierSparse B u) (smaller : SparseBinaryDiagonal.Earlier P u) :
        Edge P u := by
      rcases known with cash|⟨earlier,lt⟩
      · exact sparse_paid inv live below pu (Or.inl cash)
      · have rC : V (2*u)=2*u := TriplingOneFamilySparseRequests.rank_at_sparse earlier
        have rB : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse live
        have profile := profile_of_double earlier
        have gate : Q P (2*u) := below _ (by omega) (by omega) (by rwa [rC,rB])
        exact (physical_substitution inv profile smaller).mp gate
    have all := fill_units inv recover (test P inv B pos live r4 below)
    have wp : 0<w := by obtain ⟨i,eq⟩ := odd; omega
    exact (edge_iff_tower inv wp rfl).mp (all _ (Nat.mul_pos (Nat.pow_pos (by decide)) wp) fee)

omit hp in
theorem collatz_iff_three_units : (∀ n, 0<n → ReachesOne n) ↔ ThreeUnitTest := by
  constructor
  · intro c P inv B bottom below s w odd _ near fee fresh
    exact collatz_iff_three_test.mp c P inv B bottom below s w odd near fee fresh
  · intro test
    apply collatz_iff_three_test.mpr
    intro P inv B bottom below s w odd _ fee _
    have all := fill_units inv (fun u pu _ cash _ => three_paid inv bottom below pu cash)
      (test P inv B bottom below)
    have wp : 0<w := by obtain ⟨i,eq⟩ := odd; omega
    exact (edge_iff_tower inv wp rfl).mp (all _ (Nat.mul_pos (Nat.pow_pos (by decide)) wp) fee)

/-- The first positive integer whose invariant label differs from the label of one. -/
def FirstSource (P : ℕ→Prop) (m : ℕ) : Prop :=
  0 < m ∧ ¬(P m ↔ P 1) ∧ ∀ n, 0<n → n < m → (P n ↔ P 1)

private theorem first_edge_of_source {m : ℕ} (mp : 0 < m) (bad : ¬(P m ↔ P 1)) :
    ∃ u, FirstEdge P u ∧ 9*u≤8*(m+1) := by
  classical
  have witness : ∃ u, 0<u ∧ 9*u≤8*(m+1) ∧ ¬Edge P u := by
    by_contra none
    apply bad
    apply PhysicalBinaryWindow.labels_through hp m _ m mp le_rfl
    intro z zp fee
    by_contra fail
    exact none ⟨z,zp,fee,fail⟩
  let u:=Nat.find witness
  obtain ⟨up,fee,fail⟩ := Nat.find_spec witness
  refine ⟨u,⟨up,fail,?_⟩,fee⟩
  intro z zp zu
  by_contra miss
  exact Nat.find_min witness zu ⟨zp,by change 9*u≤8*(m+1) at fee; omega,miss⟩

private theorem first_source_above_eight {m : ℕ} (src : FirstSource P m) : 8 < m := by
  by_contra! small
  have finite : ∀ n : Fin 9, 0<n.val → ∃ j : Fin 12, shortcutStep^[j.val] n.val=1 := by
    decide +kernel
  obtain ⟨j,hj⟩ := finite ⟨m,by omega⟩ src.1
  have eqn : shortcutStep^[j.val] m=1 := hj
  exact src.2.1 (eqn ▸ OneFamilyChainEndToEnd.label_iterate hp j.val m)

/-- Quantitative placement of the first source, first binary edge, and first
sparse gate for the same invariant. Each minimum is taken in its own full
domain. The sparse upper bound uses the source itself as the wallet witness. -/
theorem first_source_indices {m : ℕ} (src : FirstSource P m) :
    ∃ u B, FirstEdge P u ∧ FirstSparseGate P B ∧ Residual4 B ∧ u%3≠0 ∧
      u < m ∧ m≤8*u-1 ∧ 9*u≤8*(m+1) ∧ 2*u≤B ∧ B<196609*m ∧ (B=2*u ↔ S (2*u)) := by
  obtain ⟨u,first,fee⟩ := first_edge_of_source hp src.1 src.2.1
  obtain ⟨B,gate,r4,low,_,eqn⟩ := first_failure_bracket hp first
  have mp := first_source_above_eight hp src
  have up := first.1
  have lower : m≤8*u-1 := by
    by_contra! lt
    exact first.2.1 ((src.2.2 _ (by omega) (by omega)).trans (src.2.2 _ (by omega) lt).symm)
  have upper : B<196609*m := by
    by_contra! paid
    exact src.2.1 (OriginalSparseFirstFailure.paid_of_earlier hp gate.2.2.2 src.1 paid)
  exact ⟨u,B,first,gate,r4,(first_edge_canonical hp first).1,by omega,lower,fee,low,upper,eqn⟩

open OneFamilyComponentMinimum (joined_label joined_step)
open private meeting_iff_all_labels meeting_of_reachesOne from Collatz.Community.Ledger.OriginalSparseFirstFailure

/-- A meeting uses two arbitrary finite clocks on the ordinary shortcut map. -/
abbrev BinaryMeeting (u : ℕ) := OneFamilyComponentMinimum.Joined (4*u-1) (8*u-1)

def FirstBinarySeparation (u : ℕ) : Prop :=
  0<u ∧ ¬BinaryMeeting u ∧ ∀ z, 0<z → z<u → BinaryMeeting z

def FirstSparseSeparation (B : ℕ) : Prop :=
  0<B ∧ S B ∧ ¬OneFamilyComponentMinimum.Joined B (9*B-1) ∧ ∀ C, 0<C → S C → C<B → OneFamilyComponentMinimum.Joined C (9*C-1)

omit hp in
/-- At every given cutoff, the binary comparisons have ordinary orbit meetings
exactly when each shortcut-invariant label agrees on those pairs. -/
theorem meeting_prefix (N : ℕ) :
    (∀ u, 0<u → u≤N → BinaryMeeting u) ↔
      ∀ P : ℕ→Prop, (∀ n, P n ↔ P (shortcutStep n)) → Window P 1 N := by
  constructor
  · intro h P inv u up fee
    exact joined_label inv (h u up (by omega))
  · intro all u up small
    exact (meeting_iff_all_labels _ _).mpr (fun P inv => all P inv u up (by omega))

omit hp in
/-- For the least hypothetical nonconverging integer the first failures can
be chosen using the ordinary orbits themselves. Every earlier pair meets,
even if different nontrivial components exist. -/
theorem first_ordinary_separations {m : ℕ} (mp : 0 < m) (bad : ¬ReachesOne m)
    (prior : ∀ n, 0<n → n < m → ReachesOne n) :
    ∃ u B, FirstBinarySeparation u ∧ FirstSparseSeparation B ∧
      ¬OriginalSparseFirstFailure.Callback B ∧ Residual4 B ∧ u%3≠0 ∧
      u < m ∧ m≤8*u-1 ∧ 9*u≤8*(m+1) ∧ 2*u≤B ∧ B<196609*m ∧ (B=2*u ↔ S (2*u)) := by
  classical
  have one : ReachesOne 1 := (reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩
  have src : FirstSource ReachesOne m :=
    ⟨mp,fun eqn => bad (eqn.mpr one),fun n pos lt => iff_of_true (prior n pos lt) one⟩
  have inv := OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
  have large := first_source_above_eight inv src
  obtain ⟨i,edge,icap⟩ := first_edge_of_source inv mp src.2.1
  have witness : ∃ u, 0<u ∧ 9*u≤8*(m+1) ∧ ¬BinaryMeeting u :=
    ⟨i,edge.1,icap,fun meet => edge.2.1 (joined_label inv meet)⟩
  let u:=Nat.find witness
  obtain ⟨up,fee,miss⟩ := Nat.find_spec witness
  change 0<u at up
  change 9*u≤8*(m+1) at fee
  change ¬BinaryMeeting u at miss
  have earlier (z : ℕ) (zp : 0<z) (zu : z<u) : BinaryMeeting z := by
    by_contra no
    exact Nat.find_min witness zu ⟨zp,by omega,no⟩
  have sourceBound : m≤8*u-1 := by
    by_contra! under
    exact miss (meeting_of_reachesOne (prior _ (by omega) (by omega)) (prior _ (by omega) under))
  let L:=OneFamilyComponentMinimum.Joined (4*u-1)
  have lInv : ∀ n, L n ↔ L (shortcutStep n) := joined_step _
  have fail : ¬Edge L u := fun agree => miss (agree.mp ⟨0,0,rfl⟩)
  have first : FirstEdge L u := ⟨up,fail,fun z zp zu => joined_label lInv (earlier z zp zu)⟩
  obtain ⟨B,bp,live,gate,noCallback,earlierGate,_,upper⟩ :=
    OriginalSparseFirstFailure.first_failure_of_least_counterexample mp bad prior
  have r4 : Residual4 B := by
    by_contra off
    apply gate
    apply (meeting_iff_all_labels _ _).mpr
    intro P hp
    exact TriplingFullHorizonResidual.outside_r4_step P hp B bp live off
      (OriginalSparseFirstFailure.below_of_earlier_meetings live earlierGate hp)
  have lower : 2*u≤B := by
    by_contra! lt
    apply gate
    apply (meeting_iff_all_labels _ _).mpr
    intro P hp
    change Q P B
    have form := TriplingSparsePivotWallet.sparse_index live
    change B=10+144*(B/144) at form
    rw [form]
    apply PhysicalBinaryWindow.row214 hp
    intro z zp cost
    exact joined_label hp (earlier z zp (by omega))
  refine ⟨u,B,⟨up,miss,earlier⟩,⟨bp,live,gate,earlierGate⟩,noCallback,r4,
    (first_edge_canonical lInv first).1,by omega,sourceBound,fee,lower,upper,?_⟩
  constructor
  · rintro rfl
    exact live
  · intro hit
    by_contra diff
    have q : Q L (2*u) := joined_label lInv (earlierGate _ (by omega) hit (by omega))
    exact fail ((physical_substitution lInv (profile_of_double hit) first.2.2).mp q)

abbrev NativeBottom := TriplingNineStackedThree.Bottom
abbrev NativeRank := TriplingNineStackedThree.rank

open private bottom_data from Collatz.Community.Ledger.TriplingNineStackedThree

def FirstThreeGate (P : ℕ→Prop) (B : ℕ) : Prop :=
  0<B ∧ NativeBottom B ∧ ¬Q P B ∧ ∀ C, 0<C → NativeBottom C → C<B → Q P C

/-- Any failure anywhere in the original Three induction gives a failed
bottom with its literal Below. Its rank cannot exceed that of the given
failure, since that Below would otherwise already contain the failed gate. -/
theorem first_three_of_query {c : ℕ} (cp : 0<c) (res : c%9=1) (fail : ¬Q P c) :
    ∃ B, FirstThreeGate P B ∧ TriplingAgreementBelowWith NativeRank P B ∧ B≤NativeRank c := by
  classical
  have ex : ∃ B, 0<B ∧ NativeBottom B ∧ TriplingAgreementBelowWith NativeRank P B ∧ ¬Q P B := by
    by_contra none
    apply fail
    apply TriplingNineStackedThree.agreement_of hp _ cp res
    intro b bp mod free bot below
    by_contra miss
    exact none ⟨b,bp,bot,below,miss⟩
  obtain ⟨B,bp,bot,below,miss⟩ := ex
  have br : NativeRank B=B := ThreeOriginalPrices.rank_bottom B bot
  refine ⟨B,⟨bp,bot,miss,?_⟩,below,?_⟩
  · intro C pos old small
    exact below C pos (bottom_data C old).2.1
      (by rw [show NativeRank C=C from ThreeOriginalPrices.rank_bottom C old,br]; exact small)
  · by_contra! lt
    exact fail (below c cp res (by rwa [br]))

/-- At any rank cutoff the original Three agreement is determined exactly
by the bottom rows strictly below that cutoff, with their ordinary prices. -/
theorem native_prefix (N : ℕ) :
    (∀ c, 0<c → c%9=1 → NativeRank c<N → Q P c) ↔
      ∀ b, 0<b → NativeBottom b → b<N → Q P b := by
  constructor
  · intro all b bp bot lt
    exact all b bp (bottom_data b bot).2.1 (by rwa [show NativeRank b=b from ThreeOriginalPrices.rank_bottom b bot])
  · intro bottom c cp res fee
    by_contra miss
    obtain ⟨B,first,_,small⟩ := first_three_of_query hp cp res miss
    exact first.2.2.1 (bottom B first.1 first.2.1 (small.trans_lt fee))

/-- The native callback tests every shortcut-invariant label at its own
original Three Below. -/
def NativeCallback (B : ℕ) : Prop :=
  ∀ P : ℕ→Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    TriplingAgreementBelowWith NativeRank P B → Q P B

omit hp in
theorem native_callback_meeting {B : ℕ} (bot : NativeBottom B)
    (earlier : ∀ c, 0<c → NativeBottom c → c<B → OneFamilyComponentMinimum.Joined c (9*c-1)) :
    NativeCallback B ↔ OneFamilyComponentMinimum.Joined B (9*B-1) := by
  constructor
  · intro cb
    apply (meeting_iff_all_labels _ _).mpr
    intro P inv
    apply cb P inv
    change ∀ c, 0<c → c%9=1 → NativeRank c<NativeRank B → Q P c
    rw [show NativeRank B=B from ThreeOriginalPrices.rank_bottom B bot]
    exact (native_prefix inv B).mpr (fun c cp live lt => joined_label inv (earlier c cp live lt))
  · intro meet P inv _
    exact joined_label inv meet

omit hp in
/-- Every finite prefix of literal Three bottom callbacks is equivalent
to ordinary orbit meetings on precisely those same bottom parents. -/
theorem native_meeting_prefix (N : ℕ) :
    (∀ B, 0<B → NativeBottom B → B≤N → NativeCallback B) ↔
      ∀ B, 0<B → NativeBottom B → B≤N → OneFamilyComponentMinimum.Joined B (9*B-1) := by
  constructor
  · intro callbacks B
    induction B using Nat.strong_induction_on with
    | _ B ih =>
      intro bp bot bound
      exact (native_callback_meeting bot (fun c cp live lt => ih c lt cp live (by omega))).mp
        (callbacks B bp bot bound)
  · intro meetings B bp bot bound P inv _
    exact joined_label inv (meetings B bp bot bound)

private theorem native_first_price {u C : ℕ} (edge : FirstEdge P u)
    (bot : NativeBottom C) (miss : ¬Q P C) : threeDen C*u≤threeCap C := by
  by_contra no
  apply miss
  apply bottom_of_bank hp bot
  intro z zp fee
  exact edge.2.2 z zp (lt_of_not_ge (fun le => no ((Nat.mul_le_mul_left _ le).trans fee)))

/-- The first failure for this invariant at both original ranks is localized
by the same binary index. Each rank's own Below holds at its first gate.
The constants 196609 and 1024 retain their different endpoint conventions. -/
theorem first_source_both_ranks {m : ℕ} (src : FirstSource P m) :
    ∃ u B C, FirstEdge P u ∧ FirstSparseGate P B ∧ FirstThreeGate P C ∧ Residual4 B ∧
      TriplingAgreementBelowWith V P B ∧ TriplingAgreementBelowWith NativeRank P C ∧
      u%3≠0 ∧ u < m ∧ m≤8*u-1 ∧ 9*u≤8*(m+1) ∧
      2*u≤B ∧ B<196609*m ∧ (B=2*u ↔ S (2*u)) ∧ threeDen C*u≤threeCap C ∧ C≤1024*m := by
  obtain ⟨u,B,edge,sparse,r4,unit,um,mu,fee,ub,bm,eqn⟩ := first_source_indices hp src
  have form := TriplingSparsePivotWallet.sparse_index sparse.2.1
  change B=10+144*(B/144) at form
  obtain ⟨C,native,below,_⟩ := first_three_of_query hp sparse.1 (by omega) sparse.2.2.1
  have sp := OriginalSparseComponentSeparation.below_of_earlier_labels hp sparse.2.1 sparse.2.2.2
  have top : C≤1024*m := by
    by_contra! paid
    exact src.2.1 (NativeBottom1024.native_interval hp below src.1
      (by rwa [ThreeOriginalPrices.rank_bottom C native.2.1]))
  exact ⟨u,B,C,edge,sparse,native,r4,sp,below,unit,um,mu,fee,ub,bm,eqn,
    native_first_price hp edge native.2.1 native.2.2.1,top⟩

#print axioms native_prefix
#print axioms native_meeting_prefix
#print axioms first_source_both_ranks
#print axioms first_source_indices
#print axioms meeting_prefix
#print axioms first_ordinary_separations
#print axioms earlier_deep_paid
#print axioms sparse_step
#print axioms bottom_callbacks
#print axioms collatz_iff_sparse_test
#print axioms collatz_iff_three_test
#print axioms diagonal_of_return
#print axioms collatz_iff_sparse_relay_test
#print axioms prefix_substitution
#print axioms collatz_iff_sparse_index_test
#print axioms first_failure_bracket
#print axioms first_edge_canonical
#print axioms collatz_iff_sparse_units
#print axioms collatz_iff_three_units

end CollatzConjecture.PhysicalBinaryRank
