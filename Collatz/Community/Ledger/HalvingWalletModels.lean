import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-!
# Arbitrarily late failures of the abstract one-family callback

The model keeps ordinary halving, the original request list and its numerical
bounds, and the original sparse rank. It has a different odd branch. For each
main-ray parent there is such a model in which that parent is the first
sparse nonmeeting and the literal Below holds there.
-/
namespace CollatzConjecture.HalvingWalletModels

open Function
open TriplingOneFamilySparseRequests (RequestRay source parent Q)
open TriplingMersenneSupport (paperRequests)

def base (k : ℕ) : ℕ := 154 + 144*k
def fixed (k : ℕ) : ℕ := 4*base k-1
def upper (k : ℕ) : ℕ := 9*base k-1
def periodMod (k : ℕ) : ℕ := 18*base k

def F (k x : ℕ) : ℕ :=
  if x%2=0 then x/2
  else if x%periodMod k=fixed k ∨ x%periodMod k=upper k then fixed k
  else if x%periodMod k=1 then 2 else 1

/-- The source interface with an arbitrary map, keeping the actual paper rays. -/
def SourceFor (f : ℕ → ℕ) : Prop :=
  ∀ (P : ℕ → Prop), (∀ x, P x ↔ P (f x)) → ∀ n, 1 < n →
    (∀ r∈paperRequests, ∀ t, source r t=n → Q P (parent r t)) →
    ∃ y, 0 < y ∧ y < n ∧ (P n ↔ P y)

def Live (f : ℕ → ℕ) (B : ℕ) : Prop :=
  ∃ r∈paperRequests, ∃ t, parent r t=B ∧
    ∀ j ≤ (source r t).size, source r t ≤ f^[j] (source r t)

open Classical in
noncomputable def rank (f : ℕ → ℕ) (B : ℕ) : ℕ :=
  if Live f B then B else 9*196609*B

def Hit (f : ℕ → ℕ) (y x : ℕ) : Prop := ∃ j, f^[j] x=y
def Meet (f : ℕ → ℕ) (x y : ℕ) : Prop := ∃ i j, f^[i] x=f^[j] y

private def mainRay : RequestRay := ⟨615,576,154,144⟩

private theorem main_mem : mainRay ∈ paperRequests := by
  apply List.mem_append_left
  exact List.mem_cons_self

private theorem main_source (k : ℕ) : source mainRay k=fixed k := by
  change 615+576*k=4*(154+144*k)-1
  omega

private theorem main_parent (k : ℕ) : parent mainRay k=base k := rfl

private theorem base_data (k : ℕ) :
    0 < base k ∧ base k%2=0 ∧ base k%9=1 ∧ base k < fixed k ∧
      2 < fixed k ∧ fixed k < upper k ∧ upper k < periodMod k := by
  unfold fixed upper periodMod base
  omega

theorem even_step (k x : ℕ) (h : x%2=0) : F k x=x/2 := by simp [F,h]

theorem fixed_step (k : ℕ) : F k (fixed k)=fixed k := by
  have h := base_data k
  have lt : fixed k < periodMod k := by omega
  have odd : fixed k % 2 ≠ 0 := by unfold fixed base; omega
  simp [F,odd,Nat.mod_eq_of_lt lt]

theorem upper_step (k : ℕ) : F k (upper k)=fixed k := by
  have h := base_data k
  have odd : upper k % 2 ≠ 0 := by unfold upper base; omega
  simp [F,odd,Nat.mod_eq_of_lt h.2.2.2.2.2.2]

theorem one_step (k : ℕ) : F k 1=2 := by
  have h := base_data k
  have lt : 1 < periodMod k := by omega
  have nm : 1 ≠ fixed k := by omega
  have nu : 1 ≠ upper k := by omega
  simp [F,Nat.mod_eq_of_lt lt,nm,nu]

theorem two_step (k : ℕ) : F k 2=1 := by norm_num [F]

theorem positive (k x : ℕ) (hp : 0 < x) : 0 < F k x := by
  have bm := (base_data k).2.2.2.2.1
  unfold F
  split_ifs <;> omega

theorem step_lt_of_ne (k x : ℕ) (hp : 1 < x) (ne : x≠fixed k) : F k x < x := by
  have h := base_data k
  have rem := Nat.mod_le x (periodMod k)
  unfold F
  split_ifs with even special
  · omega
  · rcases special with hm | hu <;> omega
  · omega
  · omega

theorem stays_small (k x : ℕ) (hb : x < fixed k) (j : ℕ) :
    (F k)^[j] x < fixed k := by
  have mlarge := (base_data k).2.2.2.2.1
  have stays (y : ℕ) (hy : y < fixed k) : F k y < fixed k := by
    by_cases one : y≤1
    · interval_cases y
      · simp [F]; omega
      · rw [one_step]; exact mlarge
    · have h := step_lt_of_ne k y (by omega) (by omega)
      exact h.trans hy
  induction j with
  | zero => exact hb
  | succ j ih => rw [iterate_succ_apply']; exact stays _ ih

theorem small_reaches_one (k x : ℕ) (p : 0 < x) (b : x < fixed k) : Hit (F k) 1 x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases e : x=1
    · exact ⟨0,e⟩
    · have lt := step_lt_of_ne k x (by omega) (by omega)
      obtain ⟨j,hj⟩ := ih _ lt (positive k x p) (lt.trans b)
      exact ⟨j+1,by rw [iterate_succ_apply]; exact hj⟩

private theorem near_upper_reaches_one (k y : ℕ) (odd : y%2=1)
    (lt : y < upper k) (ne : y≠fixed k) : Hit (F k) 1 y := by
  have h := base_data k
  have rem : y%periodMod k=y := Nat.mod_eq_of_lt (by omega)
  have he : F k y=1 ∨ F k y=2 := by
    unfold F
    have ny : y ≠ upper k := by omega
    simp [odd,rem,ne,ny]
    exact (em (y=1)).symm
  have p : 0 < F k y := by rcases he with h1 | h2 <;> omega
  have sm : F k y < fixed k := by rcases he with h1 | h2 <;> omega
  obtain ⟨j,hj⟩ := small_reaches_one k (F k y) p sm
  exact ⟨j+1,by rw [iterate_succ_apply]; exact hj⟩

theorem source_valid (k : ℕ) : SourceFor (F k) := by
  intro P hp n pn gates
  by_cases hm : n=fixed k
  · subst n
    have gate := gates mainRay main_mem k (main_source k)
    rw [main_parent] at gate
    change P (base k) ↔ P (upper k) at gate
    have hu : P (upper k) ↔ P (fixed k) := by
      simpa only [upper_step] using hp (upper k)
    exact ⟨base k,(base_data k).1,(base_data k).2.2.2.1,(gate.trans hu).symm⟩
  · exact ⟨F k n,positive k n (by omega),step_lt_of_ne k n pn hm,hp n⟩

theorem base_live (k : ℕ) : Live (F k) (base k) := by
  refine ⟨mainRay,main_mem,k,main_parent k,?_⟩
  intro j _
  rw [main_source]
  have fix : IsFixedPt (F k) (fixed k) := fixed_step k
  rw [fix.iterate j]

theorem live_profile {f : ℕ → ℕ} {c : ℕ} (h : Live f c) : 0 < c ∧ c%144=10 := by
  obtain ⟨r,rm,t,rfl,_⟩ := h
  obtain ⟨hc,hmod,_⟩ := (OneFamilyPaperRequestBounds.paper_ray_bounds r rm).2 t
  exact ⟨hc,hmod⟩

theorem earlier_reference (k c : ℕ) (hc : Live (F k) c) (lt : c < base k) :
    Hit (F k) 1 c ∧ Hit (F k) 1 (9*c-1) := by
  obtain ⟨cp,ph⟩ := live_profile hc
  have h := base_data k
  have even : c%2=0 := by omega
  have ltU : 9*c-1 < upper k := by unfold upper; omega
  have neM : 9*c-1≠fixed k := by
    intro he
    have e : 9*c=4*base k := by unfold fixed at he; omega
    omega
  exact ⟨small_reaches_one k c cp (by omega),near_upper_reaches_one k _ (by omega) ltU neM⟩

theorem earlier_meets (k c : ℕ) (hc : Live (F k) c) (lt : c < base k) :
    Meet (F k) c (9*c-1) := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := earlier_reference k c hc lt
  exact ⟨i,j,hi.trans hj.symm⟩

theorem hit_inv {f : ℕ → ℕ} {m : ℕ} (hm : f m=m) :
    ∀ x, Hit f m x ↔ Hit f m (f x) := by
  intro x
  constructor
  · rintro ⟨j,h⟩
    cases j with
    | zero =>
      change x=m at h
      exact ⟨0,h ▸ hm⟩
    | succ j => exact ⟨j,by rwa [iterate_succ_apply] at h⟩
  · rintro ⟨j,h⟩
    exact ⟨j+1,by rwa [iterate_succ_apply]⟩

private theorem iterate_label {f : ℕ → ℕ} {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (f x)) (i x : ℕ) :
    P x ↔ P (f^[i] x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply]; exact (hp x).trans (ih (f x))

theorem interval (k B y : ℕ) {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (F k x))
    (below : TriplingAgreementBelowWith (rank (F k)) P B)
    (yp : 0 < y) (cash : 196609*y≤rank (F k) B) : P y ↔ P 1 := by
  classical
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    by_cases e : y=1
    · rw [e]
    have descent : ∃ z, 0 < z ∧ z < y ∧ (P y ↔ P z) := by
      by_cases short : ∃ i≤y.size, (F k)^[i] y < y
      · obtain ⟨i,_,lt⟩ := short
        have allPositive (j : ℕ) : 0<(F k)^[j] y := by
          induction j with
          | zero => exact yp
          | succ j q => rw [iterate_succ_apply']; exact positive k _ q
        exact ⟨_,allPositive i,lt,iterate_label hp i y⟩
      · apply source_valid k P hp y (by omega)
        intro r rm t src
        obtain ⟨cpos,cprof,cBound⟩ := (OneFamilyPaperRequestBounds.paper_ray_bounds r rm).2 t
        have lc : Live (F k) (parent r t) := by
          refine ⟨r,rm,t,rfl,?_⟩
          intro j hj
          rw [src] at hj ⊢
          by_contra! H
          exact short ⟨j,hj,H⟩
        apply below _ cpos (by omega)
        rw [rank,ite_eq_left lc]
        rw [src] at cBound
        exact cBound.trans_le cash
    obtain ⟨z,zp,zlt,label⟩ := descent
    exact label.trans (ih z zlt zp (by omega))

theorem failing_below (k : ℕ) :
    TriplingAgreementBelowWith (rank (F k)) (Hit (F k) (fixed k)) (base k) := by
  classical
  have rB : rank (F k) (base k)=base k := by rw [rank,ite_eq_left (base_live k)]
  intro c cp _ cheaper
  rw [rB] at cheaper
  by_cases live : Live (F k) c
  · have lt : c < base k := by simpa [rank,live] using cheaper
    obtain ⟨i,j,e⟩ := earlier_meets k c live lt
    have h := hit_inv (fixed_step k)
    have lo := iterate_label h i c
    rw [e] at lo
    exact lo.trans (iterate_label h j (9*c-1)).symm
  · have cost : 9*196609*c < base k := by simpa [rank,live] using cheaper
    have h := base_data k
    have noc (n : ℕ) (lt : n < fixed k) : ¬Hit (F k) (fixed k) n := by
      rintro ⟨j,e⟩
      exact (stays_small k n lt j).ne e
    exact ⟨fun q => (noc c (by omega) q).elim, fun q => (noc (9*c-1) (by omega) q).elim⟩

theorem failing_gate (k : ℕ) :
    ¬ Q (Hit (F k) (fixed k)) (base k) := by
  intro q
  have hit : Hit (F k) (fixed k) (9*base k-1) := ⟨1,upper_step k⟩
  obtain ⟨j,hj⟩ := q.mpr hit
  exact (stays_small k (base k) (base_data k).2.2.2.1 j).ne hj

theorem arbitrary_first_failure (k : ℕ) :
    SourceFor (F k) ∧ Live (F k) (base k) ∧
    (∀ c, Live (F k) c → c < base k → Meet (F k) c (9*c-1)) ∧
    (∀ x, Hit (F k) (fixed k) x ↔ Hit (F k) (fixed k) (F k x)) ∧
    TriplingAgreementBelowWith (rank (F k)) (Hit (F k) (fixed k)) (base k) ∧
    ¬ Q (Hit (F k) (fixed k)) (base k) :=
  ⟨source_valid k,base_live k,earlier_meets k,hit_inv (fixed_step k),failing_below k,failing_gate k⟩

#print axioms arbitrary_first_failure

end CollatzConjecture.HalvingWalletModels
