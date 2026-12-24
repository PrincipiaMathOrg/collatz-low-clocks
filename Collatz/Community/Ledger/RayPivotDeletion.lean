import Collatz.Community.Ledger.Ray29PivotScreen

/-! Deletion in the labelled multigraph of a synchronous wallet.
Vertices are labels. Each helper keeps its own identity even if another
helper has identical endpoints. Edge directions can be chosen independently.
The signed specialization below concerns one fixed stream of bits. -/
namespace CollatzConjecture.RayPivotDeletion

variable {I V A W : Type}

abbrev Graph (I V : Type) := I → Bool → V
abbrev Word (I : Type) := List (I × Bool)

def walk (g : Graph I V) (t : V) : V → Word I → Prop
  | s,[] => s=t
  | s,(i,b)::w => s=g i b ∧ walk g t (g i (!b)) w

def vertices (g : Graph I V) (s : V) (w : Word I) :=
  s :: w.map fun a => g a.1 (!a.2)

def connected (g : Graph I V) (s t : V) := ∃ w, walk g t s w
def survives (g : Graph I V) (s t : V) (e : I) :=
  ∃ w, walk g t s w ∧ e ∉ w.map Prod.fst

def separates (g : Graph I V) (s t : V) (e : I) :=
  ∃ side : V → Prop, side s ∧ ¬side t ∧
    ∀ i, i≠e → (side (g i false) ↔ side (g i true))

def mandatory (g : Graph I V) (s t : V) (e : I) :=
  connected g s t ∧ ¬survives g s t e

variable {g : Graph I V} {s t : V} {w : Word I} {e : I}

theorem deletion :
    ¬survives g s t e ↔ ∀ w, walk g t s w → e ∈ w.map Prod.fst := by
  unfold survives
  simp only [not_exists,not_and,not_not]

theorem side_preserved {side : V → Prop}
    (keep : ∀ i, i≠e → (side (g i false) ↔ side (g i true)))
    (run : walk g t s w) (avoid : e ∉ w.map Prod.fst) :
    side s ↔ side t := by
  induction w generalizing s with
  | nil => rw [show s=t from run]
  | cons a w ih =>
    obtain ⟨i,b⟩:=a
    rw [walk] at run
    simp only [List.map_cons,List.mem_cons,not_or] at avoid
    rw [run.1,←ih run.2 avoid.2]
    have eq:=keep i (Ne.symm avoid.1)
    cases b
    · exact eq
    · exact eq.symm

theorem cut : ¬survives g s t e ↔ separates g s t e := by
  constructor
  · intro none
    refine ⟨fun v => ¬survives g v t e,none,?_,?_⟩
    · exact fun h=>h ⟨[],rfl,by simp⟩
    · intro i ne
      apply not_congr
      constructor
      · rintro ⟨w,run,avoid⟩
        exact ⟨(i,true)::w,⟨rfl,run⟩,by simp [Ne.symm ne,avoid]⟩
      · rintro ⟨w,run,avoid⟩
        exact ⟨(i,false)::w,⟨rfl,run⟩,by simp [Ne.symm ne,avoid]⟩
  · rintro ⟨side,left,right,keep⟩ ⟨w,run,avoid⟩
    exact right ((side_preserved keep run avoid).mp left)

theorem crossing (live : connected g s t) (side : V → Prop)
    (left : side s) (right : ¬side t)
    (keep : ∀ i, i≠e → (side (g i false) ↔ side (g i true))) :
    ¬(side (g e false) ↔ side (g e true)) := by
  intro same
  obtain ⟨w,run⟩:=live
  have all : ∀ i, side (g i false) ↔ side (g i true) := by
    intro i
    by_cases h : i=e
    · exact h.symm ▸ same
    exact keep i h
  apply right
  clear keep same
  induction w generalizing s with
  | nil => exact (show s=t from run) ▸ left
  | cons a w ih =>
    obtain ⟨i,b⟩:=a
    rw [walk] at run
    refine ih ?_ run.2
    rw [run.1] at left
    cases b
    · exact (all i).mp left
    · exact (all i).mpr left

/-- Every vertex after the first has a strictly shorter suffix walk.
This also preserves avoidance of a specified helper. -/
theorem suffix {v : V} (run : walk g t s w) (avoid : e ∉ w.map Prod.fst)
    (mem : v ∈ vertices g s w) :
    ∃ u : Word I, walk g t v u ∧ e ∉ u.map Prod.fst ∧ u.length ≤ w.length := by
  induction w generalizing s with
  | nil =>
    have h : v=s := by simpa [vertices] using mem
    exact ⟨[],h.trans run,by simp,le_rfl⟩
  | cons a w ih =>
    obtain ⟨i,b⟩:=a
    rcases List.mem_cons.mp mem with h|h
    · subst v
      exact ⟨_,run,avoid,le_rfl⟩
    rw [walk] at run
    have tail : e ∉ w.map Prod.fst := fun bad=>avoid (List.mem_cons_of_mem _ bad)
    obtain ⟨u,p,q,n⟩:=ih run.2 tail h
    exact ⟨u,p,q,by simpa using Nat.le.step n⟩

theorem shorten (run : walk g t s w) (avoid : e ∉ w.map Prod.fst)
    (minimal : ∀ u : Word I, walk g t s u → e ∉ u.map Prod.fst → w.length ≤ u.length) :
    (vertices g s w).Nodup := by
  induction w generalizing s with
  | nil => simp [vertices]
  | cons a w ih =>
    obtain ⟨i,b⟩:=a
    rw [walk] at run
    simp only [List.map_cons,List.mem_cons,not_or] at avoid
    change (s::vertices g (g i (!b)) w).Nodup
    refine List.nodup_cons.mpr ⟨?_,ih run.2 avoid.2 ?_⟩
    · intro mem
      obtain ⟨u,p,q,n⟩:=suffix run.2 avoid.2 mem
      have bad:=minimal u p q
      simp only [List.length_cons] at bad
      omega
    · intro u p q
      have a:=minimal ((i,b)::u) ⟨run.1,p⟩ (by simp [avoid.1,q])
      simpa using a

theorem simple_path :
    ¬survives g s t e ↔
    ∀ w, walk g t s w → (vertices g s w).Nodup → e ∈ w.map Prod.fst := by
  classical
  refine ⟨fun h w p _ => deletion.mp h w p,?_⟩
  intro all live
  have possible : ∃ n : ℕ, ∃ u : Word I, walk g t s u ∧ e ∉ u.map Prod.fst ∧ u.length=n := by
    obtain ⟨u,p,q⟩:=live
    exact ⟨_,u,p,q,rfl⟩
  obtain ⟨u,p,q,k⟩:=Nat.find_spec possible
  refine q (all u p (shorten p q ?_))
  intro z a b
  rw [k]
  exact Nat.find_min' possible ⟨z,a,b,rfl⟩

theorem dominator (live : connected g s t) :
    mandatory g s t e ↔
    ∃ side : V → Prop, side s ∧ ¬side t ∧
      ∀ i, (side (g i false) ↔ side (g i true)) ↔ i≠e := by
  constructor
  · intro m
    obtain ⟨side,l,r,k⟩:=cut.mp m.2
    exact ⟨side,l,r,fun i=>⟨fun a h=>crossing live side l r k (h ▸ a),k i⟩⟩
  · rintro ⟨side,l,r,k⟩
    exact ⟨live,cut.mpr ⟨side,l,r,fun i=>(k i).mpr⟩⟩

#print axioms deletion
#print axioms cut
#print axioms simple_path
#print axioms dominator

/-- Under a coarsening of the label equivalence relation every old
witness continues to work with the very same helper sequence. -/
def project (g : Graph I A) (f : A → V) : Graph I V := fun i b => f (g i b)

theorem coarsen {edges : Graph I A} {x y : A} {p : A → V} {q : A → W}
    (le : ∀ a b, p a=p b → q a=q b)
    (run : walk (project edges p) (p y) (p x) w) :
    walk (project edges q) (q y) (q x) w := by
  induction w generalizing x with
  | nil => exact le x y run
  | cons a w ih =>
    obtain ⟨i,b⟩:=a
    rw [walk] at run ⊢
    exact ⟨le _ _ run.1,ih run.2⟩

open RaySynchronousPivot
variable (edges : Graph I A) (label : A → Port) (s₀ t₀ : A)
    (D U : ℤ)

def atDepth (d : ℕ) (x : A) : Port := probe d (label x) D U

def follows (d : ℕ) (w : Word I) : Prop :=
  let p:=atDepth label D U d
  walk (project edges p) (p t₀) (p s₀) w

def along (w : Word I) : Prop :=
  ∃ d : ℕ, ∃ r u : ℤ, U=D*r+2^d*u ∧
    let p:=fun i=>atBit d (label i) r
    walk (project edges p) (p t₀) (p s₀) w

theorem monotone {h d : ℕ} (le : h≤d)
    (a : follows edges label s₀ t₀ D U h w) :
    follows edges label s₀ t₀ D U d w := by
  refine coarsen (edges:=edges) (p:=atDepth label D U h)
    (q:=atDepth label D U d) (x:=s₀) (y:=t₀) ?_ a
  intro i j eq
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le le
  unfold atDepth probe at *
  rw [Nat.add_comm h k,Function.iterate_add_apply,Function.iterate_add_apply]
  exact congrArg ((step D)^[k]) eq

/-- The signed and ordinary graphs coincide at each compatible address. -/
theorem ordinary {d : ℕ} {r u : ℤ} (odd : D%2=1) (address : U=D*r+2^d*u) :
    follows edges label s₀ t₀ D U d w ↔
      let p:=fun i=>atBit d (label i) r
      walk (project edges p) (p t₀) (p s₀) w := by
  let p:=fun i=>atBit d (label i) r
  let q:=atDepth label D U d
  have equiv : ∀ i j, p i=p j ↔ q i=q j :=
    fun i j => contact odd address (label i) (label j)
  exact ⟨coarsen (edges:=edges) (x:=s₀) (y:=t₀) (p:=q) (q:=p) (fun i j=>(equiv i j).mpr),
    coarsen (edges:=edges) (x:=s₀) (y:=t₀) (p:=p) (q:=q) (fun i j=>(equiv i j).mp)⟩

variable {H k : ℕ} {R Z : ℤ}
variable (odd : D%2=1) (addr : U=D*R+2^H*Z)
  (cycle : ∀ i, returns D k (atDepth label D U H i))

include odd addr cycle in
theorem horizon :
    along edges label s₀ t₀ D U w ↔ follows edges label s₀ t₀ D U H w := by
  constructor
  · rintro ⟨d,r,z,eq,run⟩
    have curr:=(ordinary edges label s₀ t₀ D U odd eq).mpr run
    refine coarsen (edges:=edges) (x:=s₀) (y:=t₀)
      (p:=atDepth label D U d) (q:=atDepth label D U H) ?_ curr
    exact fun i j h => (stable (cycle i) (cycle j)).mp ⟨d,h⟩
  · exact fun h=>⟨H,R,Z,addr,(ordinary edges label s₀ t₀ D U odd addr).mp h⟩

/-- No recurrence is needed if a finite depth is the objective. -/
theorem up_to (H : ℕ) :
    (∃ d ≤ H, follows edges label s₀ t₀ D U d w) ↔ follows edges label s₀ t₀ D U H w := by
  exact ⟨fun ⟨_,le,a⟩=>monotone edges label s₀ t₀ D U le a,fun a=>⟨H,le_rfl,a⟩⟩

/- A helper is compulsory on this address exactly when removing it
disconnects the quotient at a single certified horizon. -/
include odd addr cycle in
theorem all_depths (e : I) :
    (∃ w, along edges label s₀ t₀ D U w) ∧
      (∀ w, along edges label s₀ t₀ D U w → e ∈ w.map Prod.fst) ↔
      let p:=atDepth label D U H
      mandatory (project edges p) (p s₀) (p t₀) e := by
  have eq : ∀ w, along edges label s₀ t₀ D U w ↔ follows edges label s₀ t₀ D U H w :=
    fun _ => horizon edges label s₀ t₀ D U odd addr cycle
  simp only [eq,mandatory,deletion,connected,follows]

include odd addr cycle in
theorem persistent_cut (e : I) :
    (∀ w, along edges label s₀ t₀ D U w → e ∈ w.map Prod.fst) ↔
      let p:=atDepth label D U H
      separates (project edges p) (p s₀) (p t₀) e := by
  have eq : ∀ w, along edges label s₀ t₀ D U w ↔ follows edges label s₀ t₀ D U H w :=
    fun _ => horizon edges label s₀ t₀ D U odd addr cycle
  simp only [eq,←cut,deletion,follows]

#print axioms ordinary
#print axioms monotone
#print axioms horizon
#print axioms all_depths
#print axioms persistent_cut
end CollatzConjecture.RayPivotDeletion
