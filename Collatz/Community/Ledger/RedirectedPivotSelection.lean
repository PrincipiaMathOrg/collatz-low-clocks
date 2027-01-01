import Collatz.Community.Ledger.PairedCollisionData
import Collatz.Community.Ledger.TriplingPaperPackedTable

import Collatz.Community.Ledger.BoundedPivotWitnesses

/-! Strengthening BoundedPivotWitnesses.prescribed_pivots.
The choice of minima and requests adapts its determinant argument
to a change of the compared endpoints, preserving physical labels.
Redirect a request to a single forced pivot whenever its lower
endpoint can be changed below all eligible issuers. Price labels
and issuing sources remain literal. -/

namespace CollatzConjecture.RedirectedPivotSelection

open OneFamilyComponentMinimum ActualSparseIncidence ForcedSparsePivotPath
open TriplingRankedPivotCore (B U)
open TriplingSparseRankedPivots (SparsePivot)
open BoundedPivotWitnesses TriplingMersenneSupport Relation Matrix

def Issuer (x c : ℕ) := 1 < x ∧ ComponentMin x ∧ Usable x c

def Allows (c h : ℕ) : Prop :=
  OnPath c h ∧ OneFamilyComponentMinimum.Joined (9*c-1) (U h) ∧
    ∀ x, Issuer x c → Low x c ∧ Low x (B h)

def Redirect (c : ℕ) := ∃ h, Allows c h

private theorem transfer {x a b : ℕ} (e : OneFamilyComponentMinimum.Joined a b) :
    Low x a ↔ Low x b := by
  apply joined_label _ e
  intro z
  unfold Low
  exact exists_congr fun y => and_congr_right fun _ =>
    and_congr_right fun _ => joined_step y z

private theorem lower {x k : ℕ} (h : B k < 8*x+2) : Low x (B k) := by
  unfold B at h
  exact ⟨1+18*k, by omega, by omega, 1, 4, (lower_rep k).symm⟩

theorem Allows.budget {x c h : ℕ} (a : Allows c h) (ix : Issuer x c) :
    x < 4*B h := by
  by_contra no
  have pos : 0 < B h := by unfold B; omega
  have up : Low x (U h) := ⟨4*B h-1, by omega, by omega, 2, 0, upper_rep pos⟩
  exact ix.2.2.2.2.1 ⟨(a.2.2 x ix).1,(transfer a.2.1).mpr up⟩

/-- A request small at every issuer can always be redirected. -/
theorem redirect_of_small {c z : ℕ} (iz : Issuer z c)
    (small : ∀ x, Issuer x c → c < 8*x+2) : Redirect c := by
  classical
  have sp : S c := (request_bounds iz.2.1 iz.2.2.1).1
  have low (x : ℕ) (ix : Issuer x c) : Low x c := by
    have h := small x ix
    have eq := TriplingSparsePivotWallet.sparse_index sp
    rw [eq] at h ⊢
    exact lower h
  have high : ¬ Low z (9*c-1) := fun l => iz.2.2.2.2.1 ⟨low z iz,l⟩
  have absent : ¬OneFamilyComponentMinimum.Joined (9*c-1) c :=
    fun a => high ((transfer a).mpr (low z iz))
  obtain ⟨s,hs,hb⟩ := forced_expansion sp
  have nz : (∑ j ∈ s, (bit (9*c-1) (B j) + bit (9*c-1) (9*B j-1))) ≠ 0 := by
    rw [← hb _ (bit_step _)]
    have self : OneFamilyComponentMinimum.Joined (9*c-1) (9*c-1) := ⟨0,0,rfl⟩
    simp [bit,absent,self]
  obtain ⟨h,hmem,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  have size := (hs h hmem).2.1
  have bot (x : ℕ) (ix : Issuer x c) := lower (size.trans_lt (small x ix))
  have other : ¬ OneFamilyComponentMinimum.Joined (9*c-1) (B h) :=
    fun a => high ((transfer a).mpr (bot z iz))
  refine ⟨h,hs h hmem,?_,fun x ix => ⟨low x ix,bot x ix⟩⟩
  unfold U
  by_contra miss
  simp [bit,other,miss] at hn

noncomputable def proxy (c : ℕ) : ℕ := by
  classical
  exact if h : Redirect c then B h.choose else c

private theorem new_path {m : ℕ} (gt : 1 < m) (mn : ComponentMin m) :
    ∃ y, 0 < y ∧ y < m ∧ ∃ s : Finset ℕ,
      (∀ c ∈ s, Usable m c) ∧ Boundary proxy s m y := by
  classical
  let R := Move proxy (Usable m)
  let P := EqvGen R m
  have ev := EqvGen.is_equivalence R
  have start : P m := ev.refl _
  have carry {a b : ℕ} (h : R a b) : P a ↔ P b := by
    have e : EqvGen R a b := .rel _ _ h
    exact ⟨fun ha => ev.trans ha e,fun hb => ev.trans hb (ev.symm e)⟩
  have inv : ∀ n, P n ↔ P (shortcutStep n) := fun _ => carry (Or.inl rfl)
  suffices ∃ y, 0 < y ∧ y < m ∧ P y by
    obtain ⟨y,py,lt,path⟩ := this
    exact ⟨y,py,lt,support path⟩
  by_contra no
  have out {v : ℕ} (l : Low m v) : ¬ P v := by
    obtain ⟨y,py,lt,meet⟩ := l
    exact fun h => no ⟨y,py,lt,(joined_label inv meet).mpr h⟩
  have gates (c : ℕ) (hu : Usable m c) : P c ↔ P (9*c-1) := by
    have hp : P (proxy c) ↔ P (9*proxy c-1) := carry (Or.inr ⟨c,hu,rfl,rfl⟩)
    by_cases red : Redirect c
    · have a : Allows c red.choose := red.choose_spec
      obtain ⟨lc,lb⟩ := a.2.2 m ⟨gt,mn,hu⟩
      rw [proxy,dite_eq_left red] at hp
      exact iff_of_false (out lc) (fun h => out lb (hp.mpr ((joined_label inv a.2.1).mp h)))
    · simpa [proxy,red] using hp
  obtain ⟨y,py,lt,s,ok,bdy⟩ := usable_path gt
  let F := fun v => if P v then (1 : ZMod 2) else 0
  have invF : ∀ v, F v = F (shortcutStep v) := fun v => if_congr (inv v) rfl rfl
  have zero : F m + F y = 0 := by
    rw [bdy F invF]
    apply Finset.sum_eq_zero
    intro c hc
    have e : F c = F (9*c-1) := if_congr (gates c (ok c hc)) rfl rfl
    change F c + F (9*c-1) = 0
    rw [e,CharTwo.add_self_eq_zero]
  have ny : ¬P y := fun h => no ⟨y,py,lt,h⟩
  simp [F,start,ny] at zero

/- The deletion bits and determinant selection below follow the proof
of BoundedPivotWitnesses. Here the entry takes its two labels at
proxy c and the Descent property is required only at minima. -/
private def Side (p : ℕ) := EqvGen (Move B (fun j => SparsePivot j ∧ j ≠ p)) (B p)

private noncomputable def lab (p x : ℕ) : ZMod 2 := by
  classical
  exact if Side p x then 1 else 0

private theorem same {p x y : ℕ}
    (e : Move B (fun j => SparsePivot j ∧ j ≠ p) x y) :
    lab p x = lab p y := by
  classical
  have ev := EqvGen.is_equivalence (Move B (fun j => SparsePivot j ∧ j ≠ p))
  have h : Side p x ↔ Side p y :=
    ⟨fun a => ev.trans a (.rel _ _ e), fun a => ev.trans a (ev.symm (.rel _ _ e))⟩
  unfold lab
  exact if_congr h rfl rfl

private theorem invariant (p x : ℕ) : lab p x = lab p (shortcutStep x) :=
  same (Or.inl rfl)

private theorem separates {p : ℕ} (hp : SparsePivot p) :
    lab p (B p) + lab p (9 * B p - 1) = 1 := by
  have self : Side p (B p) := .refl _
  have no : ¬Side p (9 * B p - 1) := by
    intro h
    obtain ⟨s, hs, hb⟩ := support h
    have e : ({p} : Finset ℕ) = s :=
      unique_support (by simpa using hp) (fun i hi => (hs i hi).1)
        (fun _ _ => by rw [Finset.sum_singleton]) hb
    exact (hs p (e ▸ Finset.mem_singleton_self p)).2 rfl
  simp [lab, self, no]

/-- A nonzero test on a sparse comparison detects a forced pivot. -/
private theorem detects {p c : ℕ} (sp : TriplingMersenneSupport.S c)
    (ne : lab p c + lab p (9 * c - 1) ≠ 0) : OnPath c p := by
  obtain ⟨s, hs, hb⟩ := forced_expansion sp
  rw [hb _ (invariant p)] at ne
  obtain ⟨j, hj, nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  by_cases e : j = p
  · exact e ▸ hs j hj
  · have he : lab p (B j) = lab p (9 * B j - 1) :=
      same (Or.inr ⟨j, ⟨(hs j hj).1, e⟩, rfl, rfl⟩)
    exact False.elim (nz (by rw [he, CharTwo.add_self_eq_zero]))

private noncomputable def entry (p c : ℕ) : ZMod 2 := by
  classical
  exact if LocalIssuer p c then lab p (proxy c) + lab p (9 * proxy c - 1) else 0

private def Descent (y : ℕ → ℕ) (s : ℕ → Finset ℕ) : Prop :=
  ∀ m, 1 < m → ComponentMin m → 0 < y m ∧ y m < m ∧
    (∀ c ∈ s m, Usable m c) ∧ Boundary proxy (s m) m (y m)

private theorem exists_descent : ∃ y s, Descent y s := by
  have h (m : ℕ) : ∃ z : ℕ, ∃ t : Finset ℕ, 1 < m → ComponentMin m → 0 < z ∧ z < m ∧
      (∀ c ∈ t, Usable m c) ∧ Boundary proxy t m z := by
    by_cases gt : 1 < m ∧ ComponentMin m
    · obtain ⟨z, pz, lt, t, ht⟩ := new_path gt.1 gt.2
      exact ⟨z, t, fun _ _ => ⟨pz, lt, ht⟩⟩
    · exact ⟨0, ∅, fun h i => (gt ⟨h,i⟩).elim⟩
  choose y s hs using h
  exact ⟨y, s, hs⟩

private noncomputable def column (s : ℕ → Finset ℕ) (p m : ℕ) :=
  ∑ c ∈ s m, entry p c

private theorem exact_column {y s} (d : Descent y s) {p m : ℕ} (gt : 1 < m)
    (mn : ComponentMin m) (small : m < 4 * B p) :
    column s p m = lab p m + lab p (y m) := by
  classical
  obtain ⟨_, _, ok, hb⟩ := d m gt mn
  rw [hb _ (invariant p)]
  apply Finset.sum_congr rfl
  intro c hc
  have h : LocalIssuer p c := ⟨m, gt, mn, small, ok c hc⟩
  simp [entry, h]

private theorem along (p x k : ℕ) : lab p x = lab p (shortcutStep^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact (invariant p x).trans (ih _)

/-- Descent to the root uses only component minima at most the start.
Truncating rows at their own budgets leaves the stated identity intact. -/
private theorem descend {y s} (d : Descent y s) (x : ℕ) (px : 0 < x) :
    ∃ L : List ℕ, (∀ m ∈ L, 1 < m ∧ ComponentMin m ∧ m ≤ x) ∧
      ∀ p, x < 4 * B p → (L.map (column s p)).sum = lab p x + lab p 1 := by
  classical
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases gt : 1 < x
    · by_cases mn : ComponentMin x
      · obtain ⟨py, lt, _⟩ := d x gt mn
        obtain ⟨L, ok, eq⟩ := ih _ lt py
        refine ⟨x :: L, ?_, ?_⟩
        · intro m hm
          rcases List.mem_cons.mp hm with rfl | h
          · exact ⟨gt, mn, le_rfl⟩
          · obtain ⟨a, b, c⟩ := ok m h
            exact ⟨a, b, c.trans lt.le⟩
        · intro p budget
          rw [List.map_cons, List.sum_cons, exact_column d gt mn budget,
            eq p (lt.trans budget), add_assoc, ← add_assoc (lab p (y x)),
            CharTwo.add_self_eq_zero, zero_add]
      · unfold ComponentMin at mn
        push Not at mn
        obtain ⟨z, pz, ⟨i, j, meet⟩, lt⟩ := mn
        obtain ⟨L, ok, eq⟩ := ih z lt pz
        refine ⟨L, ?_, ?_⟩
        · intro m hm
          obtain ⟨a, b, c⟩ := ok m hm
          exact ⟨a, b, c.trans lt.le⟩
        · intro p budget
          rw [eq p (lt.trans budget), along p x i, meet, ← along p z j]
    · have one : x = 1 := by omega
      subst x
      exact ⟨[], by simp, fun p _ => by simp [CharTwo.add_self_eq_zero]⟩

private theorem expand_unit {y s} (d : Descent y s) (q : ℕ) (hq : SparsePivot q) :
    ∃ L : List ℕ, (∀ m ∈ L, 1 < m ∧ ComponentMin m ∧ m < 4 * B q) ∧
      ∀ p, q ≤ p → (L.map (column s p)).sum = if p = q then 1 else 0 := by
  have bq : 0 < B q := by unfold B; omega
  obtain ⟨L, hl, el⟩ := descend d _ bq
  obtain ⟨R, hr, er⟩ := descend d (4 * B q - 1) (by omega)
  refine ⟨L ++ R, ?_, ?_⟩
  · intro m h
    rcases List.mem_append.mp h with a | a
    · obtain ⟨gt, mn, le⟩ := hl _ a
      exact ⟨gt, mn, by omega⟩
    · obtain ⟨gt, mn, le⟩ := hr _ a
      exact ⟨gt, mn, by omega⟩
  · intro p le
    have cmp : B q ≤ B p := by unfold B; omega
    rw [List.map_append, List.sum_append, el p (by omega), er p (by omega),
      along p (4 * B q - 1) 2, upper_rep bq, add_add_add_comm,
      CharTwo.add_self_eq_zero, add_zero]
    by_cases e : p = q
    · subst p
      simpa using separates hq
    · have eq : lab p (B q) = lab p (9 * B q - 1) :=
        same (Or.inr ⟨q, ⟨hq, Ne.symm e⟩, rfl, rfl⟩)
      simp [eq, e, CharTwo.add_self_eq_zero]

variable {n : ℕ}

private theorem select_minima {y s} (d : Descent y s)
    (p : Fin n → ℕ) (ord : StrictMono p) (hp : ∀ j, SparsePivot (p j)) :
    ∃ m : Fin n → ℕ, Function.Injective m ∧
      (∀ j, 1 < m j ∧ ComponentMin (m j) ∧ m j < 4 * B (p j)) ∧
      (Matrix.of fun i j => column s (p i) (m j)).det ≠ 0 := by
  classical
  choose L ok h using fun j => expand_unit d _ (hp j)
  let v := fun (j : Fin n) (a : Fin (L j).length) (i : Fin n) =>
    column s (p i) ((L j).get a)
  let A := Matrix.of (fun i j => ∑ a, v j a i)
  have tri (i j : Fin n) (le : j ≤ i) : A i j = if i = j then 1 else 0 := by
    have he := h j (p i) (ord.monotone le)
    have sum : ((L j).map (column s (p i))).sum = A i j := by
      change _ = ∑ a, column s (p i) ((L j).get a)
      rw [← List.sum_ofFn]
      change _ = (List.ofFn (column s (p i) ∘ (L j).get)).sum
      rw [← List.map_ofFn, List.ofFn_get]
    rw [← sum, he]
    exact if_congr ord.injective.eq_iff rfl rfl
  have up : A.IsUpperTriangular := by
    intro i j lt
    have ne : i ≠ j := ne_of_gt lt
    simpa [ne] using tri i j lt.le
  have hd : A.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular up]
    simp [fun i => tri i i le_rfl]
  obtain ⟨a, ha⟩ := DependentIncidence.choose_column v hd
  let m := fun j => (L j).get (a j)
  exact ⟨m, DistinctIncidenceSelection.labels_injective (fun x i => column s (p i) x) m ha,
    fun j => ok j _ (List.get_mem (L j) (a j)), ha⟩

private theorem select_requests {y s} (d : Descent y s)
    (p m : Fin n → ℕ) (gt : ∀ j, 1 < m j ∧ ComponentMin (m j))
    (hd : (Matrix.of fun i j => column s (p i) (m j)).det ≠ 0) :
    ∃ c : Fin n → ℕ, Function.Injective c ∧
      (∀ j, Usable (m j) (c j)) ∧
      ∃ σ : Equiv.Perm (Fin n), ∀ j, entry (p (σ j)) (c j) ≠ 0 := by
  classical
  let v := fun (j : Fin n) (a : ↥(s (m j))) (i : Fin n) => entry (p i) a.val
  have eq : (Matrix.of fun i j => ∑ a, v j a i) =
      Matrix.of (fun i j => column s (p i) (m j)) := by
    ext i j
    exact Finset.sum_coe_sort (s (m j)) (entry (p i))
  obtain ⟨a, ha⟩ := DependentIncidence.choose_column v (by rw [eq]; exact hd)
  let c := fun j => (a j).val
  refine ⟨c, DistinctIncidenceSelection.labels_injective (fun x i => entry (p i) x) c ha,
    fun j => (d (m j) (gt j).1 (gt j).2).2.2.1 _ (a j).property, ?_⟩
  exact DistinctIncidenceSelection.selected_incident (A := c)
    (fun x i => entry (p i) x) (fun i x => entry (p i) x ≠ 0) (fun _ _ h => h) ha

private theorem read_entry {p c : ℕ} (sp : S c) (nz : entry p c ≠ 0) :
    LocalIssuer p c ∧ OnPath c p ∧
      (Redirect c → ∀ x, Issuer x c → x < 4 * B p) := by
  classical
  by_cases sm : LocalIssuer p c
  · have ne : lab p (proxy c) + lab p (9 * proxy c - 1) ≠ 0 := by
      simpa [entry,sm] using nz
    refine ⟨sm,?_⟩
    by_cases red : Redirect c
    · have a : Allows c red.choose := red.choose_spec
      rw [proxy,dite_eq_left red] at ne
      have eq := self_only a.1.1 (detects a.1.1.1 ne)
      rw [←eq]
      exact ⟨a.1,fun _ _ ix => a.budget ix⟩
    · rw [proxy,dite_eq_right red] at ne
      exact ⟨detects sp ne,fun h => (red h).elim⟩
  · simp [entry,sm] at nz

/-- All physical labels remain distinct. -/
theorem redirected (p : Fin n → ℕ) (ord : StrictMono p)
    (hp : ∀ j, SparsePivot (p j)) :
    ∃ m c : Fin n → ℕ, ∃ σ : Equiv.Perm (Fin n), Witnesses p m c σ ∧
      ∀ j, Redirect (c j) → m j < 4 * B (p (σ j)) := by
  classical
  obtain ⟨y, s, d⟩ := exists_descent
  obtain ⟨m, im, hm, hd⟩ := select_minima d p ord hp
  obtain ⟨c, ic, hc, σ, he⟩ := select_requests d p m (fun j => ⟨(hm j).1,(hm j).2.1⟩) hd
  have bd (j : Fin n) := request_bounds (hm j).2.1 (hc j).1
  have cond (j : Fin n) := read_entry (bd j).1 (he j)
  refine ⟨m,c,σ,⟨im,ic,hm,hc,fun j => (cond j).2.1,fun j => (cond j).1,?_,?_⟩,?_⟩
  · intro j
    obtain ⟨t,_,mn,small,req,_⟩ := (cond j).1
    have hi := (request_bounds mn req).2
    exact ⟨(hc j).2.1,(bd j).2,(cond j).2.1.2.1,by omega⟩
  · intro i j e
    have path := (cond i).2.1
    rw [e] at path
    exact ord.injective (self_only (hp j) path).symm
  · exact fun j red => (cond j).2.2 red _ ⟨(hm j).1,(hm j).2.1,hc j⟩

/-- The smaller minimum issues this very price as a large request,
together with a different request within the retained range. -/
def LargeClash (p m c : ℕ) : Prop :=
  ∃ t, Issuer t c ∧ t < 4 * B p ∧ t < m ∧ 8*t+2 ≤ c ∧
    ∃ b, Request t b ∧ t < 4*b ∧ b ≠ c

theorem large_collision (p : Fin n → ℕ) (ord : StrictMono p)
    (hp : ∀ j, SparsePivot (p j)) :
    ∃ m c : Fin n → ℕ, ∃ σ : Equiv.Perm (Fin n), Witnesses p m c σ ∧
      ∀ j, 4 * B (p (σ j)) ≤ m j → LargeClash (p (σ j)) (m j) (c j) := by
  obtain ⟨m,c,σ,w,r⟩ := redirected p ord hp
  refine ⟨m,c,σ,w,?_⟩
  intro j bad
  have im : Issuer (m j) (c j) :=
    ⟨(w.heights j).1,(w.heights j).2.1,w.usable j⟩
  have tiny : ∃ t, Issuer t (c j) ∧ 8*t+2 ≤ c j := by
    by_contra! no
    exact bad.not_gt (r j (redirect_of_small im no))
  obtain ⟨x,ix,sx⟩ := tiny
  obtain ⟨u,gu,mu,bu,hu⟩ := w.local_issuer j
  have small : ∃ t, Issuer t (c j) ∧ t < 4 * B (p (σ j)) ∧ 8*t+2 ≤ c j := by
    by_cases bx : x < 4 * B (p (σ j))
    · exact ⟨x,ix,bx,sx⟩
    · exact ⟨u,⟨gu,mu,hu⟩,bu,by omega⟩
  obtain ⟨t,it,bt,st⟩ := small
  have lt := bt.trans_le bad
  refine ⟨t,it,bt,lt,st,?_⟩
  rcases it.2.2.2.2.2 with both | rich
  · have up {z : ℕ} (l : Low (t+1) z) : Low (m j) z := by
      obtain ⟨y,py,ly,meet⟩ := l
      exact ⟨y,py,by omega,meet⟩
    exact ((w.usable j).2.2.1 ⟨up both.1,up both.2⟩).elim
  · obtain ⟨a,b,ra,rb,ne,la,lb⟩ := rich
    by_cases e : b = c j
    · exact ⟨a,ra,by omega,by omega⟩
    · exact ⟨b,rb,lb,e⟩

#print axioms redirected
#print axioms large_collision
end CollatzConjecture.RedirectedPivotSelection

namespace CollatzConjecture.RedirectedPivotSelection
open OneFamilyComponentMinimum ActualSparseIncidence ForcedSparsePivotPath
open TriplingRankedPivotCore (B U)
open TriplingSparseRankedPivots (SparsePivot)
open BoundedPivotWitnesses TriplingMersenneSupport

private theorem early_tip {c z r : ℕ} (sp : S c)
    (low : ∀ i, OnPath c i → Low r (B i)) (high : ¬Low r z)
    (different : bit z c + bit z (9*c-1) ≠ 0) :
    ∃ j, OnPath c j ∧ OneFamilyComponentMinimum.Joined z (U j) ∧ r < 4*B j := by
  classical
  obtain ⟨s,hs,b⟩ := forced_expansion sp
  rw [b _ (bit_step z)] at different
  obtain ⟨j,hj,neq⟩ := Finset.exists_ne_zero_of_sum_ne_zero different
  have left : ¬OneFamilyComponentMinimum.Joined z (B j) :=
    fun e => high ((transfer e).mpr (low j (hs j hj)))
  have right : OneFamilyComponentMinimum.Joined z (U j) := by
    unfold U
    by_contra no
    simp [bit,left,no] at neq
  refine ⟨j,hs j hj,right,?_⟩
  by_contra h
  have pos : 0 < B j := by unfold B; omega
  exact high ((transfer right).mpr ⟨4*B j-1,by omega,by omega,2,0,upper_rep pos⟩)

/-- When the smaller issuer equals the lower representative, two
different earlier true pivots have to meet the two components at
their upper endpoints. Both lower endpoints lie below x. -/
theorem equality_tips {x m c : ℕ} (ix : ComponentMin x) (lt : x < m)
    (im : Issuer m c) (eq : c = 8*x+2)
    (np : ∀ j, c = B j → ¬SparsePivot j) :
    ∃ a b, a ≠ b ∧ OnPath c a ∧ OnPath c b ∧
      B a < c ∧ B b < c ∧ Low x (B a) ∧ Low x (B b) ∧
      OneFamilyComponentMinimum.Joined x (U a) ∧
      OneFamilyComponentMinimum.Joined (9*c-1) (U b) ∧
      x < 4*B a ∧ m < 4*B b := by
  classical
  have sp := (request_bounds im.2.1 im.2.2.1).1
  have str (j : ℕ) (hj : OnPath c j) : B j < c :=
    lt_of_le_of_ne hj.2.1 (fun e => np j e.symm hj.1)
  have small (j : ℕ) (hj : OnPath c j) : Low x (B j) :=
    lower ((str _ hj).trans_eq eq)
  have smaller (j : ℕ) (hj : OnPath c j) : Low m (B j) :=
    lower (by have := str j hj; omega)
  have first : OneFamilyComponentMinimum.Joined x c := by
    obtain ⟨k,rfl⟩ : ∃ k, c = B k := ⟨_,TriplingSparsePivotWallet.sparse_index sp⟩
    have ex : x = 1 + 18*k := by unfold B at eq; omega
    rw [ex]
    exact ⟨1,4,(lower_rep k).symm⟩
  have bot : Low m c := by
    rw [TriplingSparsePivotWallet.sparse_index sp]
    apply lower
    have := TriplingSparsePivotWallet.sparse_index sp
    omega
  have top : ¬Low m (9*c-1) := fun h => im.2.2.2.2.1 ⟨bot,h⟩
  have apart : ¬OneFamilyComponentMinimum.Joined (9*c-1) c :=
    fun e => top ((transfer e).mpr bot)
  have upper : ¬OneFamilyComponentMinimum.Joined x (9*c-1) := by
    intro meet
    exact top ((transfer meet).mp ((transfer first).mpr bot))
  have fixed : ¬Low x x := by
    rintro ⟨y,py,ly,j⟩
    obtain ⟨i,k,e⟩ := j
    exact ly.not_ge (ix y py ⟨k,i,e.symm⟩)
  have self : OneFamilyComponentMinimum.Joined (9*c-1) (9*c-1) := ⟨0,0,rfl⟩
  obtain ⟨a,ha,ja,ba⟩ := early_tip sp small fixed (by simp [bit,first,upper])
  obtain ⟨b,hb,jb,bb⟩ := early_tip sp smaller top (by simp [bit,apart,self])
  refine ⟨a,b,?_,ha,hb,str _ ha,str _ hb,small _ ha,small _ hb,ja,jb,ba,bb⟩
  intro e
  subst b
  exact top ((transfer jb).mpr ((transfer ja).mp ((transfer first).mpr bot)))

#print axioms equality_tips
end CollatzConjecture.RedirectedPivotSelection

namespace CollatzConjecture.ThreeIssuers
open TriplingPaperOccupancyCensus
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport

def zeroRow : RequestRay := ⟨615,576,154,144⟩
def firstRow : RequestRay := ⟨21735,13824,55018,34992⟩
def secondRow : RequestRay := ⟨886011,497664,262522,147456⟩

def permitted (r : RequestRay) : Bool :=
  let g := Nat.gcd r.parentStride 35831808
  decide (r.parentBase%g = 999802%g → r=zeroRow ∨ r=firstRow ∨ r=secondRow)

/- Use the exact numeric row identity of TriplingPaperPackedTable.
The conjunction by groups follows OneFamilyRequestStrideCensus. -/
def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
def chunkPass (p : PackedChunk) := (readChunk p).all permitted
def passGroup (g : List PackedChunk) := g.all chunkPass

private theorem prepend {p : PackedChunk} {ps : List PackedChunk}
    (ok : chunkPass p = true) (tail : passGroup ps = true) : passGroup (p::ps)=true :=
  Bool.and_eq_true_iff.mpr ⟨ok,tail⟩

set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
private theorem rows00 : passGroup numericGroup00 = true := by
  unfold numericGroup00
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows01 : passGroup numericGroup01 = true := by
  unfold numericGroup01
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows02 : passGroup numericGroup02 = true := by
  unfold numericGroup02
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows03 : passGroup numericGroup03 = true := by
  unfold numericGroup03
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows04 : passGroup numericGroup04 = true := by
  unfold numericGroup04
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows05 : passGroup numericGroup05 = true := by
  unfold numericGroup05
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows06 : passGroup numericGroup06 = true := by
  unfold numericGroup06
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows07 : passGroup numericGroup07 = true := by
  unfold numericGroup07
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows08 : passGroup numericGroup08 = true := by
  unfold numericGroup08
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows09 : passGroup numericGroup09 = true := by
  unfold numericGroup09
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

private theorem rows10 : passGroup numericGroup10 = true := by
  unfold numericGroup10
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows11 : passGroup numericGroup11 = true := by
  unfold numericGroup11
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows12 : passGroup numericGroup12 = true := by
  unfold numericGroup12
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows13 : passGroup numericGroup13 = true := by
  unfold numericGroup13
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows14 : passGroup numericGroup14 = true := by
  unfold numericGroup14
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows15 : passGroup numericGroup15 = true := by
  unfold numericGroup15
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows16 : passGroup numericGroup16 = true := by
  unfold numericGroup16
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows17 : passGroup numericGroup17 = true := by
  unfold numericGroup17
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows18 : passGroup numericGroup18 = true := by
  unfold numericGroup18
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

private theorem join (gg : List (List PackedChunk)) :
    (gg.flatten.flatMap readChunk).all permitted = gg.all passGroup := by
  induction gg with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatten_cons,List.flatMap_append,List.all_append,
      List.all_cons,ih,passGroup,List.all_flatMap]
    rfl

private theorem whole_cons (g : List PackedChunk) (gs : List (List PackedChunk))
    (head : passGroup g = true) (tail : gs.all passGroup = true) :
    (g::gs).all passGroup = true := Bool.and_eq_true_iff.mpr ⟨head,tail⟩

private theorem all_groups : verifiedPackedGroups.all passGroup = true := by
  unfold verifiedPackedGroups
  refine whole_cons numericGroup00 _ rows00 ?_
  refine whole_cons numericGroup01 _ rows01 ?_
  refine whole_cons numericGroup02 _ rows02 ?_
  refine whole_cons numericGroup03 _ rows03 ?_
  refine whole_cons numericGroup04 _ rows04 ?_
  refine whole_cons numericGroup05 _ rows05 ?_
  refine whole_cons numericGroup06 _ rows06 ?_
  refine whole_cons numericGroup07 _ rows07 ?_
  refine whole_cons numericGroup08 _ rows08 ?_
  refine whole_cons numericGroup09 _ rows09 ?_
  refine whole_cons numericGroup10 _ rows10 ?_
  refine whole_cons numericGroup11 _ rows11 ?_
  refine whole_cons numericGroup12 _ rows12 ?_
  refine whole_cons numericGroup13 _ rows13 ?_
  refine whole_cons numericGroup14 _ rows14 ?_
  refine whole_cons numericGroup15 _ rows15 ?_
  refine whole_cons numericGroup16 _ rows16 ?_
  refine whole_cons numericGroup17 _ rows17 ?_
  refine whole_cons numericGroup18 _ rows18 ?_
  rfl

private theorem joined (xs : List RequestRay) (gg : List (List PackedChunk)) (heads : xs.all permitted = true)
    (all_groups : gg.all passGroup = true) :
    (xs ++ gg.flatten.flatMap readChunk).all permitted = true := by
  rw [List.all_append,join,heads,all_groups]; rfl

theorem all_prices : paperRequests.all permitted = true :=
  (congrArg (fun xs : List RequestRay => xs.all permitted) original_numeric_rows).trans
    (joined initialRequests verifiedPackedGroups (by decide +kernel) all_groups)

open ActualSparseIncidence PairedInitialClocks OneFamilyComponentMinimum

/-- No cofactor restriction. Every source of the given physical request
is one of three explicit integers. -/
theorem only_three {q x : ℕ}
    (req : Request x (c q)) : x=t q ∨ x=m q ∨ x=4*c q-1 := by
  obtain ⟨r,mem,k,src,par⟩ := req
  let g := Nat.gcd r.parentStride 35831808
  have h : r.parentBase%g = 999802%g := by
    have a : r.parentStride*k%g=0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
    have b : 35831808*q%g=0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
    have e := congrArg (fun x => x%g) par
    change (r.parentBase+r.parentStride*k)%g=(999802+35831808*q)%g at e
    rwa [Nat.add_mod, Nat.add_mod 999802,a,b,add_zero,add_zero,
      Nat.mod_mod,Nat.mod_mod] at e
  have fine := List.all_eq_true.mp all_prices r mem
  unfold permitted at fine
  have choices := of_decide_eq_true fine h
  rcases choices with rfl | rfl | rfl <;>
    simp only [source,parent,zeroRow,firstRow,secondRow,c,t,m] at * <;> omega

/-- The row-zero source joins m via the upper representative. -/
theorem exclude_zero (q : ℕ) : ¬ ComponentMin (4*c q-1) := by
  have high : 0 < c q := by unfold c;omega
  have first : shortcutStep (4*c q-1) = 6*c q-1 := by
    rw [shortcutStep_of_mod_two_eq_one (by omega)]
    omega
  have top : shortcutStep^[2] (4*c q-1) = 9*c q-1 := by
    change shortcutStep (shortcutStep (4*c q-1)) = _
    rw [first, shortcutStep_of_mod_two_eq_one (by omega)]
    omega
  have hit : shortcutStep^[9] (4*c q-1) = shortcutStep^[4] (m q) := by
    rw [show 9=7+2 by rfl,iterate_add_apply,top]
    exact (meeting_m q).2
  intro mn
  have h := mn (m q) (by unfold m;omega) ⟨9,4,hit⟩
  unfold m c at h
  omega

def Shared (q : ℕ) : Prop :=
  ∃ x y, x < y ∧ ComponentMin x ∧ ComponentMin y ∧ Request x (c q) ∧ Request y (c q)

theorem pair_eq {q x y : ℕ}
    (lt : x < y) (mx : ComponentMin x) (my : ComponentMin y)
    (rx : Request x (c q)) (ry : Request y (c q)) :
    x=t q ∧ y=m q := by
  have neq : ∀ z, ComponentMin z → z ≠ 4*c q-1 := by
    rintro _ h rfl
    exact exclude_zero q h
  have a := only_three rx
  have b := only_three ry
  have l : t q < m q := by unfold t m;omega
  have := neq x mx
  have := neq y my
  omega

theorem shared_iff (q : ℕ) :
    Shared q ↔ ComponentMin (t q) ∧ ComponentMin (m q) := by
  constructor
  · rintro ⟨x,y,lt,mx,my,rx,ry⟩
    obtain ⟨rfl,rfl⟩ := pair_eq lt mx my rx ry
    exact ⟨mx,my⟩
  · rintro ⟨a,b⟩
    have r := PairedLiteralRows.requests q
    exact ⟨t q,m q,by unfold t m;omega,a,b,r.2.1,r.2.2⟩

theorem none_iff (q : ℕ) :
    (∀ x, Request x (c q) → ¬ComponentMin x) ↔
    ¬ComponentMin (t q) ∧ ¬ComponentMin (m q) := by
  constructor
  · intro h
    have r := PairedLiteralRows.requests q
    exact ⟨h _ r.2.1,h _ r.2.2⟩
  · rintro ⟨a,b⟩ x rx
    rcases only_three rx with rfl | rfl | rfl
    · exact a
    · exact b
    · exact exclude_zero q

/-- Every issuer on this entire affine family is too large to supply
the shared price as a large request. -/
theorem price_small {q x : ℕ} (req : Request x (c q)) : c q < 8*x+2 := by
  rcases only_three req with rfl | rfl | rfl <;> simp only [t,m,c] <;> omega

#print axioms all_prices
#print axioms shared_iff
#print axioms none_iff
#print axioms price_small
end CollatzConjecture.ThreeIssuers

namespace CollatzConjecture.ThreeIssuers
open PairedInitialClocks BoundedPivotWitnesses RedirectedPivotSelection
open TriplingRankedPivotCore (B)
open TriplingSparseRankedPivots (SparsePivot)

/-- Simultaneous in all q, regardless of whether either specific
source has actually been ruled out as a component minimum. -/
theorem prescribed {n : ℕ} (p : Fin n → ℕ) (ord : StrictMono p)
    (hp : ∀ j, SparsePivot (p j)) :
    ∃ x y : Fin n → ℕ, ∃ σ : Equiv.Perm (Fin n), Witnesses p x y σ ∧
      ∀ j, 4 * B (p (σ j)) ≤ x j →
        LargeClash (p (σ j)) (x j) (y j) ∧ ∀ q, y j ≠ c q := by
  obtain ⟨x,y,σ,w,bad⟩ := large_collision p ord hp
  refine ⟨x,y,σ,w,?_⟩
  intro j hbad
  refine ⟨bad j hbad,?_⟩
  intro q eq
  obtain ⟨t,it,_,_,big,_⟩ := bad j hbad
  rw [eq] at it big
  exact big.not_gt (price_small it.2.2.1)

/-- In any selection, even before redirection, an exception
at this price identifies both minima without a choice of row. -/
theorem identifies {n : ℕ} {p x y : Fin n → ℕ} {σ : Equiv.Perm (Fin n)}
    (w : Witnesses p x y σ) {j : Fin n} {q : ℕ}
    (eq : y j = c q) (bad : 4 * B (p (σ j)) ≤ x j) :
    x j = m q ∧ t q < 4 * B (p (σ j)) ∧ Shared q := by
  obtain ⟨u,_,mu,lo,lt,ru,rx,_⟩ := w.collision bad
  rw [eq] at ru rx
  have mx := (w.heights j).2.1
  obtain ⟨e,f⟩ := pair_eq lt mu mx ru rx
  exact ⟨f,by rw [← e]; exact lo,u,x j,lt,mu,mx,ru,rx⟩

#print axioms prescribed
#print axioms identifies
end CollatzConjecture.ThreeIssuers
