import Collatz.Community.Ledger.SparseGateOrdinaryObstruction
import Collatz.Community.Ledger.SparseGateDensityZero

/-! Removing the bounded ordinary neighbourhood of all sparse-gate endpoints
preserves the lower density of an ordinary rejecting progression. The only
asymptotic input is absolute density zero of the literal gate-parent set. -/
namespace CollatzConjecture.SparseGateReachDensity
open SparseGateOrdinaryObstruction

/-- A single cutoff works for the entire eventually periodic ordinary decision. -/
theorem eventually_periodic (L : ℕ) : ∃ A, ∀ n ≥ A,
    shortDescent L (n+6^L) ↔ shortDescent L n := by
  classical
  let D := (6:ℕ)^L
  have dp : 0<D := by dsimp [D]; positivity
  have per (r : Fin D) : ∃ K, ∀ k ≥ K,
      shortDescent L (r.val+D*(k+1)) ↔ shortDescent L (r.val+D*k) := by
    rcases settles_on_residue L r.val with ⟨K,h⟩|⟨K,h⟩
    · exact ⟨K,fun k hk=>⟨fun _=>h k hk,fun _=>h (k+1) (by omega)⟩⟩
    · exact ⟨K,fun k hk=>⟨fun p=>False.elim (h (k+1) (by omega) p),
        fun p=>False.elim (h k hk p)⟩⟩
  choose K stable using per
  let J := (Finset.univ : Finset (Fin D)).sup K
  refine ⟨D*J,?_⟩
  intro n hn
  let r : Fin D := ⟨n%D,Nat.mod_lt n dp⟩
  have hj : J ≤ n/D := (Nat.le_div_iff_mul_le dp).mpr (by simpa [Nat.mul_comm] using hn)
  have bounded : K r ≤ J := Finset.le_sup (Finset.mem_univ r)
  have st := stable r (n/D) (bounded.trans hj)
  have decomp : r.val+D*(n/D)=n := Nat.mod_add_div .. 
  rwa [Nat.mul_succ,←Nat.add_assoc,decomp] at st

noncomputable def starts (p : ℕ→Prop) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range X).filter p

theorem mem_starts {p : ℕ→Prop} {X x : ℕ} : x∈starts p X ↔ x<X ∧ p x := by
  classical
  simp [starts]

/-- Elementary natural density zero, with arbitrary integral inverse error. -/
def NullCount (p : ℕ→Prop) : Prop :=
  ∀ k : ℕ, ∃ A, ∀ X ≥ A, k*(starts p X).card  ≤  X

/-- The ledger's absolute zero-density proof gives exactly the counting
hypothesis needed by the finite gate-neighbour transfer. -/
theorem literal_null : NullCount TriplingMersenneSupport.S := by
  classical
  intro k
  by_cases empty : k=0
  · subst k; exact ⟨0,by simp⟩
  have kp : (0:ℝ)<k := by exact_mod_cast (Nat.pos_of_ne_zero empty)
  obtain ⟨A,small⟩ := SparseGateDensityZero.S_zeroDensity (1/(k:ℝ)) (by positivity)
  refine ⟨A,?_⟩
  intro X hX
  have bound := small X hX
  change ((starts TriplingMersenneSupport.S X).card:ℝ) ≤ 1/(k:ℝ)*(X:ℝ) at bound
  have scaled := mul_le_mul_of_nonneg_left bound kp.le
  rw [←mul_assoc,mul_one_div_cancel kp.ne',one_mul] at scaled
  exact_mod_cast scaled

/-- A lower natural density of at least 1/D. -/
def LowerShare (D : ℕ) (p : ℕ→Prop) : Prop :=
  ∀ k : ℕ, ∃ A, ∀ X ≥ A, (k-1)*X  ≤  k*D*(starts p X).card

def gateSite (gate : ℕ→Prop) (n : ℕ) := gate n ∨ ∃ b, gate b ∧ n=9*b-1

theorem null_gate_sites {gate : ℕ→Prop} (zero : NullCount gate) :
    NullCount (gateSite gate) := by
  classical
  intro k
  obtain ⟨A,low⟩ := zero (2*k)
  refine ⟨A,?_⟩
  intro X hX
  let F := starts gate X
  have sub : starts (gateSite gate) X ⊆ F ∪ F.image (fun b=>9*b-1) := by
    intro n hn
    obtain ⟨small, own|⟨b,gb,eq⟩⟩ := mem_starts.mp hn
    · exact Finset.mem_union_left _ (mem_starts.mpr ⟨small,own⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,mem_starts.mpr ⟨by omega,gb⟩,eq.symm⟩)
  have size : (starts (gateSite gate) X).card  ≤  2*F.card := by
    calc
      _  ≤  _ := Finset.card_le_card sub
      _  ≤  _ := Finset.card_union_le ..
      _  ≤  2*F.card := by have := Finset.card_image_le (s:=F) (f:=fun b=>9*b-1);omega
  exact (Nat.mul_le_mul_left k size).trans (by simpa [F,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using low X hX)

private def neighbors (y : ℕ) : Finset ℕ := {y,shortcutStep y,2*y,(2*y-1)/3}

private theorem neighbor_mem {x y : ℕ} (h : edge x y) : x∈neighbors y := by
  have rev : edge y x := by rcases h with q|q|q;exact Or.inl q.symm;exact Or.inr (Or.inr q);exact Or.inr (Or.inl q)
  obtain ⟨a,e⟩ := (move_iff y x).mpr rev
  cases a with
  | idle =>
    have := Option.some.inj e; change y=x at this; simp [neighbors,←this]
  | forward =>
    have := Option.some.inj e; change shortcutStep y=x at this; simp [neighbors,←this]
  | double =>
    have := Option.some.inj e; change 2*y=x at this; simp [neighbors,←this]
  | inverseOdd =>
    change (if y%3=2 then some ((2*y-1)/3) else none) = some x at e
    split at e
    · have := Option.some.inj e; simp [neighbors,←this]
    · contradiction

theorem step_bound (x : ℕ) : shortcutStep x  ≤  2*x := by
  rw [shortcutStep]
  split <;> omega

private theorem neighbor_size (x : ℕ) : (neighbors x).card  ≤  4 := by
  unfold neighbors
  exact (Finset.card_insert_le ..).trans (by
    have u := Finset.card_insert_le (shortcutStep x) ({2*x,(2*x-1)/3} : Finset ℕ)
    have v := Finset.card_insert_le (2*x) ({(2*x-1)/3} : Finset ℕ)
    simp only [Finset.card_singleton] at v
    omega)

private theorem neighbor_bound {x y : ℕ} (h : edge x y) : y  ≤  2*x := by
  have rev : edge y x := by rcases h with q|q|q;exact Or.inl q.symm;exact Or.inr (Or.inr q);exact Or.inr (Or.inl q)
  have mem := neighbor_mem rev
  simp only [neighbors,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with e|e|e|e
  · omega
  · rw [e]; exact step_bound x
  · omega
  · omega

def near (p : ℕ→Prop) (L x : ℕ) : Prop :=
  match L with
  | 0 => p x
  | j+1 => ∃ y, edge x y ∧ near p j y

theorem null_near {p : ℕ→Prop} (zero : NullCount p) (L : ℕ) : NullCount (near p L) := by
  classical
  induction L with
  | zero => exact zero
  | succ L ih =>
    intro k
    obtain ⟨A,low⟩ := ih (8*k)
    refine ⟨A,?_⟩
    intro X hX
    let F := starts (near p L) (2*X)
    have sub : starts (near p (L+1)) X ⊆ F.biUnion neighbors := by
      intro x hx
      obtain ⟨small,y,edgeXY,ny⟩ := mem_starts.mp hx
      have bound := neighbor_bound edgeXY
      exact Finset.mem_biUnion.mpr ⟨y,mem_starts.mpr ⟨by omega,ny⟩,neighbor_mem edgeXY⟩
    have size : (starts (near p (L+1)) X).card  ≤  4*F.card := by
      calc
        _  ≤  _ := Finset.card_le_card sub
        _  ≤  _ := Finset.card_biUnion_le
        _  ≤  ∑ _y∈F,(4:ℕ) := Finset.sum_le_sum (fun y _=>neighbor_size y)
        _ = _ := by simp;ring
    have bound := low (2*X) (by omega)
    change 8*k*F.card  ≤  2*X at bound
    have mul := Nat.mul_le_mul_left k size
    nlinarith only [bound,mul]

/-- The input of every column is its positive ordinary argument or its
literal sparse gate parent, in either traversal direction. -/
def pricedEdge (gate : ℕ→Prop) (x y b : ℕ) : Prop :=
  (x=b ∧ y=shortcutStep b) ∨ (y=b ∧ x=shortcutStep b) ∨
  (gate b ∧ ((x=b ∧ y=9*b-1) ∨ (y=b ∧ x=9*b-1)))

inductive Path (gate : ℕ→Prop) : ℕ→List ℕ→ℕ→Prop
  | nil (x) : Path gate x [] x
  | cons {x y z b bs} (head : pricedEdge gate x y b) (tail : Path gate y bs z) :
    Path gate x (b::bs) z

private theorem near_extra {p : ℕ→Prop} {L x} : near p L x → near p (L+1) x :=
  fun h=>⟨x,Or.inl rfl,h⟩

private theorem near_mono {p : ℕ→Prop} {j L x} (le : j ≤ L) (found : near p j x) :
    near p L x := by
  induction L,le using Nat.le_induction with
  | base => exact found
  | succ _ _ ih => exact near_extra ih

private theorem ordinary_or_site {gate : ℕ→Prop} {x y b : ℕ}
    (h : pricedEdge gate x y b) : edge x y ∨ gateSite gate x := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨g,⟨rfl,_⟩|⟨_,eq⟩⟩
  · exact Or.inl (Or.inr (Or.inl rfl))
  · exact Or.inl (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inl g)
  · exact Or.inr (Or.inr ⟨b,g,eq⟩)

theorem ordinary_or_near {gate : ℕ→Prop} {x y : ℕ} {bs : List ℕ}
    (path : Path gate x bs y) :
    (∃ w : List Move, w.length=bs.length ∧ run w x=some y) ∨ near (gateSite gate) bs.length x := by
  induction path with
  | nil => exact Or.inl ⟨[],rfl,rfl⟩
  | @cons x u y b bs step tail ih =>
    rcases ordinary_or_site step with e|g
    · rcases ih with ⟨w,len,res⟩|nearby
      · obtain ⟨a,move⟩ := (move_iff x u).mpr e
        exact Or.inl ⟨a::w,by simp [len],by simpa [run,move] using res⟩
      · exact Or.inr ⟨u,e,nearby⟩
    · exact Or.inr (near_mono (Nat.zero_le _) (show near (gateSite gate) 0 x from g))

private theorem pad {w : List Move} {x y : ℕ} (e : run w x=some y) (n : ℕ) :
    ∃ w' : List Move, w'.length=w.length+n ∧ run w' x=some y := by
  induction n with
  | zero => exact ⟨w,by simp,e⟩
  | succ n ih =>
    obtain ⟨w',len,hit⟩ := ih
    exact ⟨Move.idle::w',by simp [len,Nat.add_assoc],by simpa [run,advance] using hit⟩

def rejecting (gate : ℕ→Prop) (L n : ℕ) : Prop :=
  ∀ bs y, Path gate n bs y → bs.length ≤ L → n<64*y

theorem reject_of_ordinary {gate : ℕ→Prop} {L n : ℕ} (no : ¬shortDescent L n)
    (free : ¬near (gateSite gate) L n) : rejecting gate L n := by
  intro bs y path len
  by_contra! cheap
  rcases ordinary_or_near path with ⟨w,wl,e⟩|hit
  · obtain ⟨w',len',hit⟩ := pad e (L-bs.length)
    exact no ⟨w',by omega,y,hit,cheap⟩
  · exact free (near_mono len hit)

/-- Every progression member is counted, except an initial prefix and the
absolute density-zero set that first encounters a sparse gate. -/
private theorem progression_count {gate : ℕ→Prop} {L r K : ℕ}
    (small : r<6^L) (miss : ∀ j ≥ K, ¬shortDescent L (r+6^L*j)) (X : ℕ) :
    X  ≤  6^L*((starts (rejecting gate L) X).card +
      (starts (near (gateSite gate) L) X).card + K + 1) := by
  classical
  let D := (6:ℕ)^L
  have dp : 0<D := by dsimp [D];positivity
  let F := Finset.Ico K (X/D)
  let f := fun j : ℕ=>r+D*j
  have inj : Function.Injective f := by
    intro a b eq
    exact Nat.eq_of_mul_eq_mul_left dp (Nat.add_left_cancel eq)
  have sub : F.image f ⊆ starts (rejecting gate L) X ∪ starts (near (gateSite gate) L) X := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨low,top⟩ := Finset.mem_Ico.mp hj
    have cap := Nat.mul_le_mul_left D (show j+1 ≤ X/D by omega)
    rw [Nat.mul_succ] at cap
    have limit := Nat.mul_div_le X D
    have fits : f j<X := by
      dsimp [f]
      change r<D at small
      omega
    by_cases nearby : near (gateSite gate) L (f j)
    · exact Finset.mem_union_right _ (mem_starts.mpr ⟨fits,nearby⟩)
    · exact Finset.mem_union_left _ (mem_starts.mpr
        ⟨fits,reject_of_ordinary (miss j low) nearby⟩)
  have count : X/D-K  ≤  (starts (rejecting gate L) X).card+
      (starts (near (gateSite gate) L) X).card := by
    have bound := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
    rw [Finset.card_image_of_injective _ inj] at bound
    simpa only [F,Nat.card_Ico] using bound
  have hi := Nat.mul_le_mul_left D (show X/D+1 ≤ (starts (rejecting gate L) X).card+
      (starts (near (gateSite gate) L) X).card+K+1 by omega)
  have split := Nat.mod_add_div X D
  have rem := Nat.mod_lt X dp
  rw [Nat.mul_succ] at hi
  change X ≤ D*_
  omega

theorem positive_lower_share {gate : ℕ→Prop} (zero : NullCount gate) (L : ℕ) :
    LowerShare (6^L) (rejecting gate L) := by
  obtain ⟨r,small,K,miss⟩ := rejecting_residue L
  let D := (6:ℕ)^L
  have zeroNear := null_near (null_gate_sites zero) L
  intro k
  obtain ⟨A,low⟩ := zeroNear (2*k*D)
  refine ⟨max A (2*k*D*(K+1)),?_⟩
  intro X big
  have estimate := progression_count (gate:=gate) small miss X
  have sparsity := low X ((le_max_left ..).trans big)
  have base := (le_max_right A (2*k*D*(K+1))).trans big
  by_cases kp : k=0
  · simp [kp]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp
  let good := (starts (rejecting gate L) X).card
  let bad := (starts (near (gateSite gate) L) X).card
  change X ≤ D*(good+bad+K+1) at estimate
  change 2*(j+1)*D*bad ≤ X at sparsity
  change (j+1-1)*X ≤ (j+1)*D*good
  have scaled := Nat.mul_le_mul_left (2*(j+1)) estimate
  simp only [Nat.add_sub_cancel]
  nlinarith only [scaled,sparsity,base]

theorem LowerShare.eventually_mono {D : ℕ} {p q : ℕ→Prop} (share : LowerShare D p)
    {C : ℕ} (transfer : ∀ n ≥ C, p n → q n) : LowerShare D q := by
  classical
  intro k
  obtain ⟨A,old⟩ := share (2*k)
  refine ⟨max A (2*k*D*C),?_⟩
  intro X big
  have incl : starts p X ⊆ starts q X ∪ Finset.range C := by
    intro n mem
    obtain ⟨hx,hp⟩ := mem_starts.mp mem
    by_cases sz : C ≤ n
    · exact Finset.mem_union_left _ (mem_starts.mpr ⟨hx,transfer n sz hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have count := (Finset.card_le_card incl).trans (Finset.card_union_le ..)
  simp only [Finset.card_range] at count
  have estimate := old X ((le_max_left ..).trans big)
  have enough := (le_max_right A (2*k*D*C)).trans big
  by_cases kz : k=0
  · simp [kz]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kz
  have scale := Nat.mul_le_mul_left (2*(j+1)*D) count
  rw [show 2*(j+1)-1=2*j+1 by omega] at estimate
  rw [Nat.succ_sub_one]
  nlinarith only [enough,estimate,scale]

end CollatzConjecture.SparseGateReachDensity
