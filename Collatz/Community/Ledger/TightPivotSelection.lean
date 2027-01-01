import Collatz.Community.Ledger.RedirectedPivotSelection

/-! On the boundary C=8t+2 choose the greatest forced pivot
whose upper endpoint meets t. The deletion bits and determinant
argument follow BoundedPivotWitnesses and RedirectedPivotSelection.
Two extra smaller descents correct the error of each changed column. -/

namespace CollatzConjecture.TightPivotSelection
open OneFamilyComponentMinimum ActualSparseIncidence ForcedSparsePivotPath
open TriplingRankedPivotCore (B U)
open TriplingSparseRankedPivots (SparsePivot)
open BoundedPivotWitnesses TriplingMersenneSupport Relation Matrix
open RedirectedPivotSelection

def Fork (c a b : ℕ) : Prop :=
  OnPath c a ∧ OnPath c b ∧ OneFamilyComponentMinimum.Joined c (U a) ∧
  OneFamilyComponentMinimum.Joined (9*c-1) (U b) ∧
  ∀ x, Issuer x c → Low x (B a) ∧ Low x (B b)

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

private theorem along (p x k : ℕ) : lab p x = lab p (shortcutStep^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact (invariant p x).trans (ih _)


private theorem via {x y : ℕ} (e : OneFamilyComponentMinimum.Joined x y) (p : ℕ) :
    lab p x = lab p y := by
  obtain ⟨i,j,h⟩ := e
  rw [along p x i,h,←along p y j]

private noncomputable def delta (a p : ℕ) : ZMod 2 := lab p (B a) + lab p (U a)

private theorem unique {a p : ℕ} (hp : SparsePivot a) (ne : delta a p ≠ 0) :
    p = a := by
  by_contra h
  have e : lab p (B a) = lab p (U a) :=
    same (Or.inr ⟨a,⟨hp,Ne.symm h⟩,rfl,rfl⟩)
  exact ne (by rw [delta,e,CharTwo.add_self_eq_zero])

private def Coding (c : ℕ) (f : ℕ → ZMod 2) : Prop :=
  (∀ p, S c → f p ≠ 0 → OnPath c p) ∧
  (∀ p m, Issuer m c → f p ≠ 0 → 4*B p ≤ m →
    ¬Redirect c ∧ ((∃ a b, Fork c a b) → Low m c →
      (∃ b, Fork c p b) ∧ ∀ d e, Fork c d e → d ≤ p)) ∧
  ∀ x, Issuer x c → ∃ u v, 0 < u ∧ u < x ∧ 0 < v ∧ v < x ∧
    ∀ p, lab p c + lab p (9*c-1) = f p + (lab p u + lab p v)

private theorem top_pair {c : ℕ} (h : ∃ a b, Fork c a b) :
    ∃ a b, Fork c a b ∧ ∀ d e, Fork c d e → d ≤ a := by
  classical
  have r : ∃ n : ℕ, ∃ a b, Fork c a b ∧ n = c-a := by
    obtain ⟨a,b,l⟩ := h
    exact ⟨_,a,b,l,rfl⟩
  obtain ⟨a,b,l,v⟩ := Nat.find_spec r
  refine ⟨a,b,l,?_⟩
  intro d e f
  have u : Nat.find r ≤ c-d := Nat.find_min' r ⟨d,e,f,rfl⟩
  have s := f.1.2.1
  unfold B at s
  omega

private theorem exists_coding (c : ℕ) : ∃ f, Coding c f := by
  classical
  by_cases red : Redirect c
  · obtain ⟨h,a⟩ := red
    refine ⟨delta h,?_,?_,?_⟩
    · intro p _ nz
      rw [unique a.1.1 nz]
      exact a.1
    · intro p m im nz bad
      rw [unique a.1.1 nz] at bad
      exact (bad.not_gt (a.budget im)).elim
    · intro x ix
      obtain ⟨⟨u,pu,lu,j⟩,v,pv,lv,k⟩ := a.2.2 x ix
      refine ⟨u,v,pu,lu,pv,lv,?_⟩
      intro p
      rw [delta,via j,via k,via a.2.1]
      have e : lab p (B h) + lab p (U h) + (lab p c + lab p (B h)) =
          lab p c + lab p (U h) + (lab p (B h) + lab p (B h)) := by ac_rfl
      rw [e,CharTwo.add_self_eq_zero,add_zero]
  by_cases split : ∃ a b, Fork c a b
  · obtain ⟨a,b,⟨pa,pb,ja,jb,lo⟩,maximal⟩ := top_pair split
    have which (p) (nz : delta a p + delta b p ≠ 0) : p=a ∨ p=b := by
      by_cases ha : delta a p ≠ 0
      · exact Or.inl (unique pa.1 ha)
      right
      exact unique pb.1 (fun h => nz (by rw [not_not.mp ha,h,add_zero]))
    refine ⟨fun p => delta a p + delta b p,?_,?_,?_⟩
    · intro p _ nz
      rcases which p nz with e | e
      · rw [e]; exact pa
      · rw [e]; exact pb
    · intro p m im nz bad
      refine ⟨red,fun _ l => ?_⟩
      rcases which p nz with e | e
      · rw [e]; exact ⟨⟨b,pa,pb,ja,jb,lo⟩,maximal⟩
      · rw [e] at bad
        have pos : 0 < B b := by unfold B; omega
        have upper : Low m (9*c-1) := by
          obtain ⟨i,j,eq⟩ := jb
          refine ⟨4*B b-1,by omega,by omega,j+2,i,?_⟩
          rw [Function.iterate_add_apply,upper_rep pos,eq]
          rfl
        exact (im.2.2.2.2.1 ⟨l,upper⟩).elim
    · intro x ix
      obtain ⟨⟨u,pu,lu,j⟩,v,pv,lv,k⟩ := lo x ix
      refine ⟨u,v,pu,lu,pv,lv,?_⟩
      intro p
      simp only [delta,via j,via k,via ja,via jb]
      have e : lab p (B a) + lab p (U a) + (lab p (B b) + lab p (U b)) +
          (lab p (B a) + lab p (B b)) = lab p (U a) + lab p (U b) +
          ((lab p (B a) + lab p (B a)) + (lab p (B b) + lab p (B b))) := by ac_rfl
      rw [e,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,add_zero,add_zero]
  refine ⟨fun p => lab p c + lab p (9*c-1),fun _ sp h => detects sp h,
    fun _ _ _ _ _ => ⟨red,fun h => (split h).elim⟩,?_⟩
  intro x ix
  exact ⟨1,1,by decide,ix.1,by decide,ix.1,fun p => by rw [CharTwo.add_self_eq_zero,add_zero]⟩

private noncomputable def code (c : ℕ) := (exists_coding c).choose
private theorem sound (c : ℕ) : Coding c (code c) := (exists_coding c).choose_spec

private noncomputable def entry (p c : ℕ) : ZMod 2 := by
  classical
  exact if LocalIssuer p c then code c p else 0

private def Descent (y : ℕ → ℕ) (s : ℕ → Finset ℕ) : Prop :=
  ∀ m, 1 < m → ComponentMin m → 0 < y m ∧ y m < m ∧
    (∀ c ∈ s m, Usable m c) ∧ Boundary id (s m) m (y m)

private theorem exists_descent : ∃ y s, Descent y s := by
  have h (m : ℕ) : ∃ z : ℕ, ∃ t : Finset ℕ, 1 < m → ComponentMin m → 0 < z ∧ z < m ∧
      (∀ c ∈ t, Usable m c) ∧ Boundary id t m z := by
    by_cases gt : 1 < m ∧ ComponentMin m
    · obtain ⟨z, pz, lt, t, ht⟩ := usable_path gt.1
      exact ⟨z, t, fun _ _ => ⟨pz, lt, ht⟩⟩
    · exact ⟨0, ∅, fun h i => (gt ⟨h,i⟩).elim⟩
  choose y s hs using h
  exact ⟨y, s, hs⟩

private noncomputable def column (s : ℕ → Finset ℕ) (p m : ℕ) :=
  ∑ c ∈ s m, entry p c

private def Expansion (s : ℕ → Finset ℕ) (x : ℕ) :=
  ∃ L : List ℕ, (∀ m ∈ L, 1 < m ∧ ComponentMin m ∧ m ≤ x) ∧
    ∀ p, x < 4 * B p → (L.map (column s p)).sum = lab p x + lab p 1

/-- The two discrepancies in each changed column are both smaller
representatives. Thus all corrections can be chosen simultaneously
for the entire suffix of rows on which the column must be exact. -/
private theorem correction {x : ℕ} {s : ℕ → Finset ℕ}
    (ih : ∀ y < x, 0 < y → Expansion s y)
    (r : Finset ℕ) (ok : ∀ c ∈ r, Issuer x c) :
    ∃ L : List ℕ, (∀ m ∈ L, 1 < m ∧ ComponentMin m ∧ m ≤ x) ∧
      ∀ p, x < 4 * B p → (∑ c ∈ r, entry p c) + (L.map (column s p)).sum =
        ∑ c ∈ r, (lab p c + lab p (9*c-1)) := by
  classical
  induction r using Finset.induction_on with
  | empty => exact ⟨[],by simp,fun _ _ => by simp⟩
  | @insert c r hc ind =>
    have ix := ok c (Finset.mem_insert_self _ _)
    obtain ⟨L,hl,el⟩ := ind (fun d hd => ok d (Finset.mem_insert_of_mem hd))
    obtain ⟨u,v,pu,lu,pv,lv,h⟩ := (sound c).2.2 x ix
    obtain ⟨A,ha,ea⟩ := ih u lu pu
    obtain ⟨D,hd,ed⟩ := ih v lv pv
    refine ⟨(A ++ D) ++ L,?_,?_⟩
    · intro m hm
      simp only [List.mem_append] at hm
      rcases hm with (h1|h2)|h3
      · obtain ⟨a,b,d⟩ := ha m h1
        exact ⟨a,b,d.trans lu.le⟩
      · obtain ⟨a,b,d⟩ := hd m h2
        exact ⟨a,b,d.trans lv.le⟩
      · exact hl m h3
    · intro p budget
      have here : LocalIssuer p c := ⟨x,ix.1,ix.2.1,budget,ix.2.2⟩
      rw [Finset.sum_insert hc,Finset.sum_insert hc,List.map_append,List.map_append,
        List.sum_append,List.sum_append,ea _ (lu.trans budget),ed _ (lv.trans budget),
        add_add_add_comm (lab p u), CharTwo.add_self_eq_zero,add_zero,
        add_add_add_comm,el _ budget,h p,entry,ite_eq_left here]

private theorem descend {y s} (d : Descent y s) (x : ℕ) (px : 0 < x) :
    ∃ L : List ℕ, (∀ m ∈ L, 1 < m ∧ ComponentMin m ∧ m ≤ x) ∧
      ∀ p, x < 4 * B p → (L.map (column s p)).sum = lab p x + lab p 1 := by
  classical
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases gt : 1 < x
    · by_cases mn : ComponentMin x
      · obtain ⟨py,lt,ok,hb⟩ := d x gt mn
        obtain ⟨L,hl,el⟩ := ih _ lt py
        obtain ⟨A,ha,ea⟩ := correction (s:=s) (x:=x) ih (s x)
          (fun c hc => ⟨gt,mn,ok c hc⟩)
        refine ⟨(x :: A) ++ L,?_,?_⟩
        · intro m hm
          simp only [List.mem_append,List.mem_cons] at hm
          rcases hm with (rfl|h)|h
          · exact ⟨gt,mn,le_rfl⟩
          · exact ha _ h
          · obtain ⟨a,b,c⟩ := hl _ h
            exact ⟨a,b,c.trans lt.le⟩
        · intro p budget
          have bound := hb _ (invariant p)
          simp only [id_eq] at bound
          rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons,
            show column s p x = ∑ c ∈ s x, entry p c by rfl,
            ea p budget,← bound,el p (lt.trans budget),add_assoc,←add_assoc (lab p (y x)),
            CharTwo.add_self_eq_zero,zero_add]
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
    LocalIssuer p c ∧ OnPath c p ∧ code c p ≠ 0 := by
  classical
  by_cases sm : LocalIssuer p c
  · have ne : code c p ≠ 0 := by simpa [entry,sm] using nz
    exact ⟨sm,(sound c).1 p sp ne,ne⟩
  · simp [entry,sm] at nz

/-- All physical labels remain distinct. -/
private theorem chosen (p : Fin n → ℕ) (ord : StrictMono p)
    (hp : ∀ j, SparsePivot (p j)) :
    ∃ m c : Fin n → ℕ, ∃ σ : Equiv.Perm (Fin n), Witnesses p m c σ ∧
      ∀ j, code (c j) (p (σ j)) ≠ 0 := by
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
  · exact fun j => (cond j).2.2

/-- At equality the selected pivot is the greatest forced pivot
attached at its upper endpoint to the least eligible issuer. -/
def Strong (p m c : ℕ) : Prop :=
  ∃ t, Issuer t c ∧ (∀ x, Issuer x c → t ≤ x) ∧ t < 4*B p ∧ t < m ∧
    8*t+2 ≤ c ∧ (∃ r, Request t r ∧ t < 4*r ∧ r ≠ c) ∧
    (c=8*t+2 → OneFamilyComponentMinimum.Joined t (U p) ∧
      ∀ d, OnPath c d → OneFamilyComponentMinimum.Joined t (U d) → d ≤ p)

private theorem sharp {p m c t : ℕ} (im : Issuer m c) (it : Issuer t c)
    (mn : ∀ x, Issuer x c → t ≤ x) (lt : t < m) (eq : c = 8*t+2)
    (np : ∀ j, c = B j → ¬SparsePivot j)
    (rule : (∃ a b, Fork c a b) → Low m c → (∃ b, Fork c p b) ∧
      ∀ d e, Fork c d e → d ≤ p) :
    OneFamilyComponentMinimum.Joined t (U p) ∧
      ∀ d, OnPath c d → OneFamilyComponentMinimum.Joined t (U d) → d ≤ p := by
  obtain ⟨a,b,_,ha,hb,_,_,_,_,ja,jb,_,_⟩ := equality_tips it.2.1 lt im eq np
  have sp := (request_bounds im.2.1 im.2.2.1).1
  have base : OneFamilyComponentMinimum.Joined t c := by
    obtain ⟨k,rfl⟩ : ∃ k, c = B k := ⟨_,TriplingSparsePivotWallet.sparse_index sp⟩
    have e : t = 1+18*k := by unfold B at eq; omega
    rw [e]
    exact ⟨1,4,(lower_rep k).symm⟩
  have same (u : ℕ) : OneFamilyComponentMinimum.Joined t u ↔
      OneFamilyComponentMinimum.Joined c u := by
    have e := joined_label (joined_step u) base
    have flip (n : ℕ) : OneFamilyComponentMinimum.Joined n u ↔
        OneFamilyComponentMinimum.Joined u n := by
      constructor <;> rintro ⟨i,j,h⟩ <;> exact ⟨j,i,h.symm⟩
    exact (flip t).trans (e.trans (flip c).symm)
  have small (j) (path : OnPath c j) (x : ℕ) (ix : Issuer x c) : Low x (B j) := by
    have sl : B j < c := lt_of_le_of_ne path.2.1 (fun e => np j e.symm path.1)
    have le := mn x ix
    refine ⟨1+18*j,by omega,?_,1,4,(lower_rep j).symm⟩
    unfold B at sl
    omega
  have mk (j) (path : OnPath c j) (hit : OneFamilyComponentMinimum.Joined t (U j)) :
      Fork c j b :=
    ⟨path,hb,(same _).mp hit,jb,fun x ix => ⟨small _ path x ix,small _ hb x ix⟩⟩
  obtain ⟨⟨k,f⟩,maximal⟩ := rule ⟨a,b,mk a ha ja⟩ ⟨t,by have := it.1; omega,lt,base⟩
  exact ⟨(same _).mpr f.2.2.1,fun d hd hit => maximal d b (mk d hd hit)⟩

theorem prescribed (p : Fin n → ℕ) (ord : StrictMono p)
    (hp : ∀ j, SparsePivot (p j)) :
    ∃ m c : Fin n → ℕ, ∃ σ : Equiv.Perm (Fin n), Witnesses p m c σ ∧
      ∀ j, 4 * B (p (σ j)) ≤ m j → Strong (p (σ j)) (m j) (c j) := by
  classical
  obtain ⟨m,c,σ,w,r⟩ := chosen p ord hp
  refine ⟨m,c,σ,w,?_⟩
  intro j bad
  have im : Issuer (m j) (c j) := ⟨(w.heights j).1,(w.heights j).2.1,w.usable j⟩
  obtain ⟨nr,rule⟩ := (sound _).2.1 _ _ im (r j) bad
  have ex : ∃ t, Issuer t (c j) := ⟨_,im⟩
  let t := Nat.find ex
  have it : Issuer t (c j) := Nat.find_spec ex
  have mn (x) (ix : Issuer x (c j)) : t ≤ x := Nat.find_min' ex ix
  obtain ⟨u,gu,mu,bu,hu⟩ := w.local_issuer j
  have bt := lt_of_le_of_lt (mn u ⟨gu,mu,hu⟩) bu
  have lt := bt.trans_le bad
  have price : 8*t+2 ≤ c j := by
    by_contra no
    apply nr
    exact redirect_of_small it (fun x ix => by have := mn x ix; omega)
  refine ⟨t,it,mn,bt,lt,price,?_,?_⟩
  · rcases it.2.2.2.2.2 with both | rich
    · have up {z : ℕ} (l : Low (t+1) z) : Low (m j) z := by
        obtain ⟨y,py,ly,meet⟩ := l
        exact ⟨y,py,by omega,meet⟩
      exact ((w.usable j).2.2.1 ⟨up both.1,up both.2⟩).elim
    · obtain ⟨a,b,ra,rb,ne,la,lb⟩ := rich
      by_cases e : b = c j
      · exact ⟨a,ra,by omega,by omega⟩
      · exact ⟨b,rb,lb,e⟩
  · intro e
    have np (d) (h : c j = B d) (pd : SparsePivot d) : False := by
      have path := w.forced j
      rw [h] at path
      have he := self_only pd path
      have lo := (w.prices j).1
      rw [he] at h
      omega
    exact sharp im it mn lt e np rule

#print axioms prescribed
end CollatzConjecture.TightPivotSelection
