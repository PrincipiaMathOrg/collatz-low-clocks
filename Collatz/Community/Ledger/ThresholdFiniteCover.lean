/- Threshold finite-cover criterion, abstract (lean-022d0cb9465a).
   Classification n-0b16f3c3b0. Standalone, no imports.

   Elementary cylinder/finite-subcover form of the compactness
   criterion: a finite list of chains covers every pivot iff at
   every pivot some listed chain has liminf mu_C > r_C.  Cylinder
   openness of each chain's validity set is an explicit hypothesis
   with a uniform depth per chain; the conclusion then also gives
   one uniform depth D for the whole finite cover.  Pivots are
   represented by natural residues; y lies in the depth-D cylinder
   of x when y % 2^D = x % 2^D.  This file does not discharge any
   callback: pointwise chains and cylinder openness at actual
   buyers remain explicit inputs. -/
namespace ThresholdFiniteCover

/-- liminf mu > r, in elementary form: some threshold m > r is
    eventually always exceeded-or-met by mu. -/
def LiminfGt (r : Nat) (mu : Nat → Nat) : Prop :=
  ∃ m, r < m ∧ ∃ N, ∀ n, N ≤ n → m ≤ mu n

theorem liminfGt_of_eventually_gt {r : Nat} {mu : Nat → Nat}
    (h : ∃ N, ∀ n, N ≤ n → r < mu n) : LiminfGt r mu := by
  obtain ⟨N, hN⟩ := h
  exact ⟨r + 1, Nat.lt_succ_self r, N, fun n hn => hN n hn⟩

theorem eventually_gt_of_liminfGt {r : Nat} {mu : Nat → Nat}
    (h : LiminfGt r mu) : ∃ N, ∀ n, N ≤ n → r < mu n := by
  obtain ⟨m, hm, N, hN⟩ := h
  exact ⟨N, fun n hn => Nat.lt_of_lt_of_le hm (hN n hn)⟩

/-- Validity of chain C at pivot x: liminf mu_C(x) > r_C. -/
def Valid {α : Type} (r : α → Nat) (mu : α → Nat → Nat → Nat)
    (C : α) (x : Nat) : Prop :=
  LiminfGt (r C) (fun n => mu C n x)

/-- A finite list of chains covers when every pivot is valid for
    some listed chain. -/
def FiniteCover {α : Type} (r : α → Nat) (mu : α → Nat → Nat → Nat)
    (chains : List α) : Prop :=
  ∀ x, ∃ C, C ∈ chains ∧ Valid r mu C x

/-- The criterion: finite cover iff pointwise threshold validity
    for some listed chain at every pivot. -/
theorem finiteCover_iff {α : Type} (r : α → Nat)
    (mu : α → Nat → Nat → Nat) (chains : List α) :
    FiniteCover r mu chains ↔
      ∀ x, ∃ C, C ∈ chains ∧ LiminfGt (r C) (fun n => mu C n x) :=
  Iff.rfl

/-- Cylinder openness with uniform depth per chain (explicit
    hypothesis): validity at x persists on the whole depth-C
    cylinder of x. -/
def CylinderOpen {α : Type} (r : α → Nat) (mu : α → Nat → Nat → Nat)
    (depth : α → Nat) : Prop :=
  ∀ C x y, Valid r mu C x →
    y % 2 ^ depth C = x % 2 ^ depth C → Valid r mu C y

def maxDepth {α : Type} (depth : α → Nat) : List α → Nat
  | [] => 0
  | C :: rest => max (depth C) (maxDepth depth rest)

theorem depth_le_maxDepth {α : Type} {depth : α → Nat} {C : α}
    {chains : List α} (hC : C ∈ chains) :
    depth C ≤ maxDepth depth chains := by
  induction chains with
  | nil => cases hC
  | cons D rest ih =>
    simp only [List.mem_cons] at hC
    unfold maxDepth
    cases hC with
    | inl h => subst h; omega
    | inr h => have := ih h; omega

theorem cylinder_mono {x y d D : Nat} (hdD : d ≤ D)
    (h : y % 2 ^ D = x % 2 ^ D) : y % 2 ^ d = x % 2 ^ d := by
  obtain ⟨k, hk⟩ : ∃ k, D = d + k := ⟨D - d, by omega⟩
  subst hk
  have hpow : (2 : Nat) ^ (d + k) = 2 ^ d * 2 ^ k := by
    rw [Nat.pow_add]
  rw [hpow] at h
  have hy : y % (2 ^ d * 2 ^ k) % 2 ^ d = y % 2 ^ d :=
    Nat.mod_mod_of_dvd y (Nat.dvd_mul_right (2 ^ d) (2 ^ k))
  have hx : x % (2 ^ d * 2 ^ k) % 2 ^ d = x % 2 ^ d :=
    Nat.mod_mod_of_dvd x (Nat.dvd_mul_right (2 ^ d) (2 ^ k))
  rw [← hy, ← hx, h]

/-- Uniform-depth finite cover: under cylinder openness, a finite
    cover is valid on whole depth-D cylinders, D = max chain depth.
    This is the elementary finite-subcover conclusion usable in the
    ledger: checking one representative per depth-D cylinder and
    one listed chain per cylinder suffices. -/
theorem uniform_depth_cover {α : Type} {r : α → Nat}
    {mu : α → Nat → Nat → Nat} {depth : α → Nat} {chains : List α}
    (hopen : CylinderOpen r mu depth)
    (hcover : FiniteCover r mu chains) :
    ∃ D, ∀ x, ∃ C, C ∈ chains ∧
      ∀ y, y % 2 ^ D = x % 2 ^ D → Valid r mu C y := by
  refine ⟨maxDepth depth chains, fun x => ?_⟩
  obtain ⟨C, hC, hvalid⟩ := hcover x
  refine ⟨C, hC, fun y hy => hopen C x y hvalid ?_⟩
  exact cylinder_mono (depth_le_maxDepth hC) hy

/-- Converse packaging: uniform-depth cylinder validity for listed
    chains implies the finite cover / pointwise threshold criterion. -/
theorem finiteCover_of_uniform_depth {α : Type} {r : α → Nat}
    {mu : α → Nat → Nat → Nat} {chains : List α}
    (h : ∃ D, ∀ x, ∃ C, C ∈ chains ∧
      ∀ y, y % 2 ^ D = x % 2 ^ D → Valid r mu C y) :
    FiniteCover r mu chains := by
  obtain ⟨D, hD⟩ := h
  intro x
  obtain ⟨C, hC, hvalid⟩ := hD x
  exact ⟨C, hC, hvalid x rfl⟩

/-- Full criterion with openness: finite cover iff uniform-depth
    cylinder cover by listed chains. -/
theorem finiteCover_iff_uniform_depth {α : Type} {r : α → Nat}
    {mu : α → Nat → Nat → Nat} {depth : α → Nat} {chains : List α}
    (hopen : CylinderOpen r mu depth) :
    FiniteCover r mu chains ↔
      ∃ D, ∀ x, ∃ C, C ∈ chains ∧
        ∀ y, y % 2 ^ D = x % 2 ^ D → Valid r mu C y :=
  ⟨uniform_depth_cover hopen, finiteCover_of_uniform_depth⟩

#print axioms finiteCover_iff
#print axioms uniform_depth_cover
#print axioms finiteCover_iff_uniform_depth

end ThresholdFiniteCover
