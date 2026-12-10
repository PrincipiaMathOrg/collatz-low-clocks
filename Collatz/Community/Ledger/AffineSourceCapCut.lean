import Collatz.Community.Ledger.HardSquareReceiptFamily

/-! Certify an ordinary component below a moving height by a finite set of affine vertices.
The certificate is closed under both shortcut directions below the height. -/
namespace CollatzConjecture.AffineSourceCapCut
open Function TriplingOrbitComponentResidual SourceWalletOrbit

structure Line where
  base : ℕ
  slope : ℕ
  deriving DecidableEq

protected def Line.eval (r : Line) (t : ℕ) := r.base+r.slope*t
private def LeLine (a b : Line) : Prop := a.base ≤ b.base ∧ a.slope ≤ b.slope
private instance (a b : Line) : Decidable (LeLine a b) := by unfold LeLine; infer_instance
private theorem eval_le {a b : Line} (h : LeLine a b) (t : ℕ) : a.eval t ≤ b.eval t :=
  Nat.add_le_add h.1 (Nat.mul_le_mul_right _ h.2)

private def Doubled (a : Line) : Line := ⟨2*a.base,2*a.slope⟩
private def OddRelation (a b : Line) : Prop := 3*a.base+1=2*b.base ∧ 3*a.slope=2*b.slope
private instance (a b : Line) : Decidable (OddRelation a b) := by unfold OddRelation; infer_instance
private theorem twice (r : Line) (t : ℕ) : (Doubled r).eval t=2*r.eval t := by
  dsimp [Doubled,Line.eval]; ring
private theorem triple {a b : Line} (h : OddRelation a b) (t : ℕ) : 3*a.eval t+1=2*b.eval t := by
  calc
    _ = (3*a.base+1)+(3*a.slope)*t := by dsimp [Line.eval]; ring
    _ = (2*b.base)+(2*b.slope)*t := by rw [h.1,h.2]
    _ = _ := by dsimp [Line.eval]; ring

private def Forward (r : Line) : Line := if r.base%2=0 then ⟨r.base/2,r.slope/2⟩
  else ⟨(3*r.base+1)/2,(3*r.slope)/2⟩
private def BackOdd (r : Line) : Line := ⟨(2*r.base-1)/3,(2*r.slope)/3⟩
private def Kept (box : List Line) (H r : Line) := LeLine H r ∨ r∈box
private instance (box : List Line) (H r : Line) : Decidable (Kept box H r) := by unfold Kept; infer_instance

/-- Each possible neighbor either belongs to the list or is at least the cutoff.
The odd inverse can also be absent on the entire progression. -/
def GoodRow (box : List Line) (H r : Line) : Prop :=
  (r = Doubled (Forward r) ∨ OddRelation r (Forward r)) ∧ Kept box H (Forward r) ∧
  Kept box H (Doubled r) ∧
  ((r.slope%3=0 ∧ r.base%3≠2) ∨ (OddRelation (BackOdd r) r ∧ Kept box H (BackOdd r)))
instance (box : List Line) (H r : Line) : Decidable (GoodRow box H r) := by unfold GoodRow; infer_instance

private theorem reverse_cases {x y : ℕ} (edge : shortcutStep y=x) : y=2*x ∨ 3*y+1=2*x := by
  rw [shortcutStep] at edge
  split at edge
  · rename_i hy
    have := Nat.even_iff.mp hy
    exact Or.inl (by omega)
  · rename_i hy
    have p : y%2≠0 := fun e => hy (Nat.even_iff.mpr e)
    exact Or.inr (by omega)

private theorem next_value {r z : Line} (rule : r=Doubled z ∨ OddRelation r z) (t : ℕ) :
    shortcutStep (r.eval t)=z.eval t := by
  rcases rule with eq|odd
  · rw [eq,twice,shortcutStep,ite_eq_left (by exact ⟨z.eval t,by omega⟩ : Even (2*z.eval t))]
    omega
  · have eq := triple odd t
    have odd' : ¬Even (r.eval t) := fun e => by have := Nat.even_iff.mp e; omega
    rw [shortcutStep,ite_eq_right odd']; omega

private def InBox (box : List Line) (t z : ℕ) := ∃ r∈box, r.eval t=z
private theorem inside {box : List Line} {H r : Line} {t z : ℕ} (keep : Kept box H r)
    (low : z < H.eval t) (eq : r.eval t=z) : InBox box t z := by
  rcases keep with h|h
  · have := eval_le h t; omega
  · exact ⟨r,h,eq⟩

private theorem closed {box : List Line} {H : Line} (checked : ∀ r∈box, GoodRow box H r)
    {t u v : ℕ} (hu : InBox box t u) (low : v < H.eval t)
    (edge : shortcutStep u=v ∨ shortcutStep v=u) : InBox box t v := by
  obtain ⟨r,mem,rfl⟩ := hu
  obtain ⟨rule,forward,even,odd⟩ := checked r mem
  rcases edge with f|b
  · exact inside forward low ((next_value rule t).symm.trans f)
  · rcases reverse_cases b with e|o
    · exact inside even low ((twice r t).trans e.symm)
    · rcases odd with ⟨div,no⟩|⟨rel,keep⟩
      · obtain ⟨k,hk⟩ : ∃ k,r.slope=3*k := ⟨r.slope/3,by omega⟩
        have ev : r.eval t=r.base+3*(k*t) := by dsimp [Line.eval]; rw [hk]; ring
        rw [ev] at o
        omega
      · have eq := triple rel t
        exact inside keep low (by omega)

/-- This argument excludes every source-wallet path below the cap, including paths whose
clocks and smaller seeds were not used to build the list. -/
theorem necessary {box : List Line} {H N : Line} (checked : ∀ r∈box, GoodRow box H r)
    (large : ∀ r∈box, N.base ≤ r.base ∧ N.slope ≤ r.slope) {t C M : ℕ}
    (cheap : C < N.eval t) (upper_in : ∃ r∈box, r.eval t=upper C)
    (yes : Accept (N.eval t) C M) : H.eval t ≤ M := by
  by_contra! low
  have nle {z : ℕ} (inside' : InBox box t z) : N.eval t ≤ z := by
    obtain ⟨r,mem,rfl⟩ := inside'
    exact eval_le (large r mem) t
  have along {a b : Fin M} (reach : (ordinaryGraph M).Reachable a b) :
      InBox box t (value a) → InBox box t (value b) := by
    obtain ⟨w⟩ := reach
    induction w with
    | nil => exact id
    | cons e _ ih =>
      intro h
      exact ih (closed checked h ((value_le _).trans_lt low) e.2)
  obtain ⟨a,b,lo,hi,j|⟨_,y,smaller,bywalk⟩⟩ := yes
  · have mark : InBox box t (value b) := hi.symm ▸ upper_in
    have h := nle (along j.symm mark)
    omega
  · have mark : InBox box t (value b) := hi.symm ▸ upper_in
    exact (Nat.not_lt_of_ge (nle (along bywalk mark))) smaller

/-- Increasing the proposed strict source budget preserves either kind of receipt. -/
theorem accept_mono_source {n m C H : ℕ} (more : n ≤ m) (yes : Accept n C H) : Accept m C H := by
  obtain ⟨a,b,lo,hi,direct|⟨⟨x,xs,ax⟩,y,ys,bywalk⟩⟩ := yes
  · exact ⟨a,b,lo,hi,Or.inl direct⟩
  · exact ⟨a,b,lo,hi,Or.inr ⟨⟨x,xs.trans_le more,ax⟩,y,ys.trans_le more,bywalk⟩⟩

/-- At any cap containing the arms, if the comparison at its tied source fails,
its exact threshold as a function of the proposed source budget is the very next integer. -/
theorem budget_iff_of_tied_failure {C M n : ℕ} (pos : 0<C) (visible : upper C ≤ M)
    (miss : ¬Accept (4*C-1) C M) : Accept n C M ↔ 4*C-1<n := by
  refine ⟨fun yes => by_contra fun le => miss (accept_mono_source (Nat.le_of_not_gt le) yes),?_⟩
  intro enough
  have upper_pos : 0<upper C := by unfold upper; omega
  have within : C ≤ upper C := by unfold upper; omega
  let a := vertex C pos (within.trans visible)
  let b := vertex (upper C) upper_pos visible
  have av : value a=C := value_vertex ..
  have bv : value b=upper C := value_vertex ..
  exact ⟨a,b,av,bv,Or.inr (cheap_earlier (bv.trans (congrArg upper av.symm)) (by rw [av]; omega))⟩

#print axioms necessary
end CollatzConjecture.AffineSourceCapCut

namespace CollatzConjecture.HardSquareSharpHeight
open AffineSourceCapCut TriplingOrbitComponentResidual HardSquareReceiptFamily
private def nline : Line := ⟨288615,1119744⟩
private def hline : Line := ⟨3463388,13436928⟩
private def box : List Line := [
  ⟨288615,1119744⟩,
  ⟨432923,1679616⟩,
  ⟨487039,1889568⟩,
  ⟨577230,2239488⟩,
  ⟨577231,2239488⟩,
  ⟨649385,2519424⟩,
  ⟨730559,2834352⟩,
  ⟨769641,2985984⟩,
  ⟨865846,3359232⟩,
  ⟨865847,3359232⟩,
  ⟨974078,3779136⟩,
  ⟨1026187,3981312⟩,
  ⟨1095839,4251528⟩,
  ⟨1154460,4478976⟩,
  ⟨1154461,4478976⟩,
  ⟨1154462,4478976⟩,
  ⟨1298770,5038848⟩,
  ⟨1298771,5038848⟩,
  ⟨1368249,5308416⟩,
  ⟨1461118,5668704⟩,
  ⟨1539281,5971968⟩,
  ⟨1539282,5971968⟩,
  ⟨1643759,6377292⟩,
  ⟨1731692,6718464⟩,
  ⟨1731693,6718464⟩,
  ⟨1731694,6718464⟩,
  ⟨1948156,7558272⟩,
  ⟨1948157,7558272⟩,
  ⟨2052374,7962624⟩,
  ⟨2191678,8503056⟩,
  ⟨2308920,8957952⟩,
  ⟨2308922,8957952⟩,
  ⟨2308924,8957952⟩,
  ⟨2465639,9565938⟩,
  ⟨2597540,10077696⟩,
  ⟨2597542,10077696⟩,
  ⟨2736498,10616832⟩,
  ⟨2922236,11337408⟩,
  ⟨3078562,11943936⟩,
  ⟨3078564,11943936⟩,
  ⟨3287518,12754584⟩,
  ⟨3463384,13436928⟩,
  ⟨3463386,13436928⟩]
private theorem rules : ∀ r∈box, GoodRow box hline r := by decide +kernel
private theorem large : ∀ r∈box, nline.base ≤ r.base ∧ nline.slope ≤ r.slope := by decide +kernel

/-- The threshold is sharp among every possible two-arm ordinary purchase in the same
physical band, with arbitrary clocks and arbitrary smaller representatives. -/
theorem least_height (t M : ℕ) : SourceWalletOrbit.Accept (origin (8*t)) (parentAt (8*t)) M ↔
    48*parentAt (8*t)-4 ≤ M := by
  refine ⟨?_,accepts_at_cap _ _⟩
  intro yes
  have nr : nline.eval t=origin (8*t) := by dsimp [Line.eval,nline,origin]; omega
  have hr : hline.eval t=48*parentAt (8*t)-4 := by dsimp [Line.eval,hline,parentAt]; omega
  have cheap : parentAt (8*t)<nline.eval t := by rw [nr]; dsimp [origin,parentAt]; omega
  have upper_in : ∃ r∈box,r.eval t=upper (parentAt (8*t)) := by
    exact ⟨⟨649385,2519424⟩,by decide,by dsimp [Line.eval,parentAt,upper]; omega⟩
  rw [←hr]
  exact necessary rules large cheap upper_in (nr.symm ▸ yes)

/-- Throughout the interval below the actual opening height, the physical comparison is
sensitive to one unit at the original source. This quantifies over every proposed budget. -/
theorem exact_budget_below (t M n : ℕ) (visible : upper (parentAt (8*t)) ≤ M)
    (low : M < 48*parentAt (8*t)-4) :
    SourceWalletOrbit.Accept n (parentAt (8*t)) M ↔ origin (8*t)<n := by
  have tie : 4*parentAt (8*t)-1 = origin (8*t) := by dsimp [parentAt,origin]; omega
  rw [←tie]
  apply budget_iff_of_tied_failure (by dsimp [parentAt]; omega) visible
  rw [tie,least_height]
  omega

#print axioms exact_budget_below
#print axioms least_height
end CollatzConjecture.HardSquareSharpHeight
