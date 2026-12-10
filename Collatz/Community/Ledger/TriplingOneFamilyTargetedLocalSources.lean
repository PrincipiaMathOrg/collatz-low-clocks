import Collatz.Community.Ledger.TriplingChargedClassRank
import Collatz.Community.Ledger.TriplingOneFamilySparseRequests


/-! Source-local word/fork semantics. Only the explicitly supplied affine
parents at the SAME source cofactor are requested. -/
namespace CollatzConjecture.TriplingOneFamilyLocalSourceWords
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label test_mod from Collatz.Community.Ledger.TriplingTowerForkRoute

def Compare (P : ℕ → Prop) (c : ℕ) : Prop := P c  ↔  P (9*c-1)
def Smaller (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ y, 0<y ∧ y<n ∧ (P n  ↔  P y)

def run (allowed : List Form) (x : Form) (w : List ℕ) : Option Form :=
  follow (fun c => decide (c ∈ allowed)) x w

theorem run_label {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n))
    (k : ℕ) (allowed : List Form) (x y : Form) (w : List ℕ)
    (purchases : ∀ c ∈ allowed, Compare P (value c k))
    (checked : run allowed x w=some y) : P (value x k)  ↔  P (value y k) := by
  exact walk_label hp
    (fun c _ _ hit => purchases c (of_decide_eq_true hit)) w x y checked

theorem word_descent {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n))
    (k : ℕ) (allowed : List Form) (x y : Form) (w : List ℕ)
    (purchases : ∀ c ∈ allowed, Compare P (value c k))
    (checked : run allowed x w=some y)
    (order : 0<y.1 ∧ y.1<x.1 ∧ y.2 ≤ x.2) : Smaller P (value x k) := by
  have label := run_label hp k allowed x y w purchases checked
  have slope := Nat.mul_le_mul_right k order.2.2
  exact ⟨value y k,by dsimp [value];omega,by dsimp [value];omega,label⟩

theorem fork_descent {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n))
    (k : ℕ) (allowed : List Form) (x mid y z : Form) (pre left right : List ℕ)
    (purchases : ∀ c ∈ allowed, Compare P (value c k))
    (prefixChecked : run allowed x pre=some mid)
    (odd : mid.1%2=1) (even : mid.2%2=0)
    (leftChecked : run allowed ((mid.1-1)/2,mid.2/2) left=some y)
    (rightChecked : run allowed (2*mid.1+1,2*mid.2) right=some z)
    (leftOrder : 0<y.1 ∧ y.1<x.1 ∧ y.2 ≤ x.2)
    (rightOrder : 0<z.1 ∧ z.1<x.1 ∧ z.2 ≤ x.2) : Smaller P (value x k) := by
  have first := run_label hp k allowed x mid pre purchases prefixChecked
  have a := run_label hp k allowed _ y left purchases leftChecked
  have b := run_label hp k allowed _ z right purchases rightChecked
  have halved : value ((mid.1-1)/2,mid.2/2) k=(value mid k-1)/2 := by
    change (mid.1-1)/2+mid.2/2*k=(mid.1+mid.2*k-1)/2
    have slope : mid.2*k=2*(mid.2/2*k) := by
      rw [←Nat.mul_assoc,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero even)]
    rw [slope]
    omega
  have doubled : value (2*mid.1+1,2*mid.2) k=2*value mid k+1 := by
    dsimp [value]
    ring
  rw [halved] at a
  rw [doubled] at b
  rcases tower_fork hp (test_mod mid.1 mid.2 k 2 1 odd even) with down | up
  · have slope := Nat.mul_le_mul_right k leftOrder.2.2
    exact ⟨value y k,by dsimp [value];omega,by dsimp [value];omega,
      first.trans (down.trans a)⟩
  · have slope := Nat.mul_le_mul_right k rightOrder.2.2
    exact ⟨value z k,by dsimp [value];omega,by dsimp [value];omega,
      first.trans (up.trans b)⟩

#print axioms run_label
#print axioms word_descent
#print axioms fork_descent
end CollatzConjecture.TriplingOneFamilyLocalSourceWords

/-! Actual twenty-patch SOURCE-LOCAL binding. Data credited to accepted
TriplingOneFamilyTargetedSources, SHA b8dce066ae60ce4c687b2b0ac41afb4c9a517c9475735ee078725a581fab7c99.
This strengthens its bounded all-family-gate interface on these twenty
rows. It does not instantiate the other rows, exclusion mask, or paid gates. -/
namespace CollatzConjecture.TriplingOneFamilyTargetedLocalSources
open TriplingAffineRoute TriplingOneFamilyLocalSourceWords
open TriplingOneFamilySparseRequests (RequestRay source parent RayBounds bounds_of_checked rayOK)
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def Requested (rays : List RequestRay) (n c : ℕ) : Prop :=
  ∃ r ∈ rays, ∃ t, source r t=n ∧ parent r t=c

def requests11852 : List RequestRay := [
  ⟨24974619,17915904,90929814634,65229815808⟩,
  ⟨24974619,17915904,1894371130,1358954496⟩,
  ⟨24974619,17915904,57541523338,41278242816⟩
]

theorem bounds11852 : RayBounds requests11852 34522 :=
  bounds_of_checked (by decide +kernel)

def allowed11852_root : List Form := [(90929814634,65229815808),(1894371130,1358954496),(57541523338,41278242816)]

theorem leaf11852_root {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed11852_root, Compare P (value c k)) :
    Smaller P (value (24974619,17915904) k) := by
  exact fork_descent hp k allowed11852_root (24974619,17915904) (2022944179,1451188224) (17779783,12754584) (17779783,12754584)
    [2,2,1,2,0,0,3,3,3,0,0,0,0,0,0,0,3,0,0,0,0,3,0,4,2,1,2,2,1,2,1,1,1,2,1,1,3,0,1,2,1,1,3,0,1,2,1,1,3,0,1] [2,1,2,2,1,1,1,1,2,1,2,0,0,3,3,3,0,3,0,0,3,3,0,0,3,3,3,0,3,3,0,0,3,0,4,2,1,2,2,2,1,2,1,2,1,1,1,1,1,1,1,1,1,1,2,1] [2,2,2,0,0,0,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,1,1,1,3,0,0,3,3,3,0,3,3,0,0,3,0,4,2,1,2,2,2,1,2,1,2,1,1,1,1,1,1,1,1,1,1,2,1] purchases
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row11852 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (t : ℕ)
    (gates : ∀ c, Requested requests11852 (value (24974619,17915904) t) c → Compare P c) :
    Smaller P (value (24974619,17915904) t) := by
  have sourceEq : value (24974619,17915904) t=value (24974619,17915904) t := by dsimp [value] <;> ring
  rw [sourceEq] at gates ⊢
  apply leaf11852_root hp t
  intro c hc
  simp only [allowed11852_root,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · apply gates
    exact ⟨⟨24974619,17915904,90929814634,65229815808⟩,by decide +kernel,t,rfl,rfl⟩
  · apply gates
    exact ⟨⟨24974619,17915904,1894371130,1358954496⟩,by decide +kernel,t,rfl,rfl⟩
  · apply gates
    exact ⟨⟨24974619,17915904,57541523338,41278242816⟩,by decide +kernel,t,rfl,rfl⟩

def requests11856 : List RequestRay := [
  ⟨32813127,17915904,175003354,95551488⟩
]

theorem bounds11856 : RayBounds requests11856 34522 :=
  bounds_of_checked (by decide +kernel)

def allowed11856_root : List Form := [(175003354,95551488)]

theorem leaf11856_root {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed11856_root, Compare P (value c k)) :
    Smaller P (value (32813127,17915904) k) := by
  exact fork_descent hp k allowed11856_root (32813127,17915904) (46720255,25509168) (23360127,12754584) (29167225,15925248)
    [2,2,2,1,2,1,2,2,1] [] [2,2,0,0,0,0,0,0,3,3,3,3,3,3,0,3,5,1,2,1,1,3,0,3] purchases
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row11856 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (t : ℕ)
    (gates : ∀ c, Requested requests11856 (value (32813127,17915904) t) c → Compare P c) :
    Smaller P (value (32813127,17915904) t) := by
  have sourceEq : value (32813127,17915904) t=value (32813127,17915904) t := by dsimp [value] <;> ring
  rw [sourceEq] at gates ⊢
  apply leaf11856_root hp t
  intro c hc
  simp only [allowed11856_root,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · apply gates
    exact ⟨⟨32813127,17915904,175003354,95551488⟩,by decide +kernel,t,rfl,rfl⟩

def requests11862 : List RequestRay := [
  ⟨24139455,17915904,10986134410,8153726976⟩,
  ⟨24139455,17915904,2441363194,1811939328⟩
]

theorem bounds11862 : RayBounds requests11862 34522 :=
  bounds_of_checked (by decide +kernel)

def allowed11862_root : List Form := [(10986134410,8153726976),(2441363194,1811939328)]

theorem leaf11862_root {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed11862_root, Compare P (value c k)) :
    Smaller P (value (24139455,17915904) k) := by
  exact word_descent hp k allowed11862_root (24139455,17915904) (22913623,17006112) [2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,0,0,0,0,0,3,0,0,0,3,0,4,2,1,2,2,1,1,1,1,1,1,2,1,2,2,2,1,1,1,1,1,1,2,2,1,2,0,0,3,3,3,3,0,0,3,3,0,3,0,0,3,3,0,0,3,3,3,3,0,0,3,0,4,2,1,2,2,2,1,1,1,1,2,2,1,2,1,2,1,2,2,1,1,1,1,1,1,3,3,3] purchases
    (by decide +kernel) (by decide +kernel)

theorem row11862 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (t : ℕ)
    (gates : ∀ c, Requested requests11862 (value (24139455,17915904) t) c → Compare P c) :
    Smaller P (value (24139455,17915904) t) := by
  have sourceEq : value (24139455,17915904) t=value (24139455,17915904) t := by dsimp [value] <;> ring
  rw [sourceEq] at gates ⊢
  apply leaf11862_root hp t
  intro c hc
  simp only [allowed11862_root,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · apply gates
    exact ⟨⟨24139455,17915904,10986134410,8153726976⟩,by decide +kernel,t,rfl,rfl⟩
  · apply gates
    exact ⟨⟨24139455,17915904,2441363194,1811939328⟩,by decide +kernel,t,rfl,rfl⟩

def requests11865 : List RequestRay := [
  ⟨18977919,17915904,639782362,603979776⟩
]

theorem bounds11865 : RayBounds requests11865 34522 :=
  bounds_of_checked (by decide +kernel)

def allowed11865_root : List Form := [(639782362,603979776)]

theorem leaf11865_root {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed11865_root, Compare P (value c k)) :
    Smaller P (value (18977919,17915904) k) := by
  exact word_descent hp k allowed11865_root (18977919,17915904) (13510647,12754584) [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,3,0,0,3,3,0,3,0,0,3,0,4,2,1,2,2,2,2,2,2,2,1,1,1,2,1,1,1,1,2,2,1,1,1,1,1,1,3,3] purchases
    (by decide +kernel) (by decide +kernel)

theorem row11865 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (t : ℕ)
    (gates : ∀ c, Requested requests11865 (value (18977919,17915904) t) c → Compare P c) :
    Smaller P (value (18977919,17915904) t) := by
  have sourceEq : value (18977919,17915904) t=value (18977919,17915904) t := by dsimp [value] <;> ring
  rw [sourceEq] at gates ⊢
  apply leaf11865_root hp t
  intro c hc
  simp only [allowed11865_root,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · apply gates
    exact ⟨⟨18977919,17915904,639782362,603979776⟩,by decide +kernel,t,rfl,rfl⟩

def requests11874 : List RequestRay := [
  ⟨33782527,71663616,2736384778,5804752896⟩,
  ⟨33782527,71663616,11531102986,24461180928⟩,
  ⟨69614335,71663616,556914682,573308928⟩,
  ⟨69614335,71663616,4757704714,4897760256⟩,
  ⟨69614335,71663616,190093544362,195689447424⟩,
  ⟨69614335,71663616,2403157894282,2473901162496⟩,
  ⟨69614335,71663616,1802368420714,1855425871872⟩,
  ⟨69614335,71663616,95046772186,97844723712⟩,
  ⟨69614335,71663616,337944078874,347892350976⟩,
  ⟨51698431,35831808,20914249114,14495514624⟩,
  ⟨51698431,35831808,19852197418,13759414272⟩,
  ⟨51698431,35831808,9926098714,6879707136⟩
]

theorem bounds11874 : RayBounds requests11874 34522 :=
  bounds_of_checked (by decide +kernel)

def allowed11874_root_0_0 : List Form := [(2736384778,5804752896),(11531102986,24461180928)]

theorem leaf11874_root_0_0 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed11874_root_0_0, Compare P (value c k)) :
    Smaller P (value (33782527,71663616) k) := by
  exact fork_descent hp k allowed11874_root_0_0 (33782527,71663616) (1081040905,2293235712) (21378006,45349632) (32067009,68024448)
    [2,2,2,2,2,2,2,2,1,2,1,1,2,1,2,0,0,3,3,2,0,0,0,0,3,0,3,0,3,2,1,2,0,0,3,3,0,3,5,1,2,1,1,1,2,1,2,2,2,1,2,0,0,3,3,3,0,0,3,0,3,0,0,0,0,3,0,3,0,3,2,1,2,0,0,3,3,0,3,5,1,2,1,1,1] [1,1,2,1,2,1,2,1,2,1,2,1,1,3,0] [2,2,1,1,2,2,1,2,1,1,2,1,1,1,1,3] purchases
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def allowed11874_root_0_1 : List Form := [(556914682,573308928),(4757704714,4897760256),(190093544362,195689447424),(2403157894282,2473901162496),(1802368420714,1855425871872),(95046772186,97844723712),(337944078874,347892350976)]

theorem leaf11874_root_0_1 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed11874_root_0_1, Compare P (value c k)) :
    Smaller P (value (69614335,71663616) k) := by
  exact fork_descent hp k allowed11874_root_0_1 (69614335,71663616) (12042940057,12397455648) (52210751,53747712) (52210751,53747712)
    [2,0,0,3,0,4,2,1,2,2,2,1,1,1,2,2,2,1,2,1,1,3,0,1,2,2,1,1,3,0,3,0,3,0,0,0,3,0,4,2,1,2,2,1,1,3,0,1] [1,1,2,0,0,3,0,3,0,0,0,0,3,0,0,0,3,0,0,3,3,0,0,3,3,0,3,3,0,3,5,1,2,1,1,1,1,1,1,2,2,1,1,1,1,1,1,3] [2,2,1,1,2,0,0,0,0,0,0,3,0,0,3,0,0,0,3,3,3,0,3,0,3,3,0,3,3,0,3,3,3,3,0,0,0,0,3,3,0,3,5,1,2,1,1,1,2,0,0,3,0,4,2,1,2,2,1,2,1,1,2,1,2,1,2,1,2,1,2,1,1,2,2,2,1,2,2,1,1,2,1,1,3,0,0,0,3,0,3,0,0,3,0,0,3,3,3,3,3,3,3,0,3,5,1,2,1,1,3,0,0,0,3,0,0,3,0,4,2,1,2,2,2,2,1,2,1,2,2,1,1,1,1,2,1,1,1,1,1,2,1,1,2,2,2,1,1,3,0,3,0,0,0,0,3,0,0,0,3,0,0,3,3,0,0,3,3,0,3,3,0,3,5,1,2,1,1,1,1,1,1,2,2,1,1,1,1,1,1,3] purchases
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def allowed11874_root_1 : List Form := [(20914249114,14495514624),(19852197418,13759414272),(9926098714,6879707136)]

theorem leaf11874_root_1 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed11874_root_1, Compare P (value c k)) :
    Smaller P (value (51698431,35831808) k) := by
  exact fork_descent hp k allowed11874_root_1 (51698431,35831808) (1490596015,1033121304) (43620551,30233088) (43620551,30233088)
    [0,3,0,0,0,0,0,3,0,0,3,0,0,3,0,4,2,1,2,2,2,2,1,1,2,2,1,1,1,1,1,1,1,2,2,1,1,2,1,2,2,1] [2,2,0,0,0,0,0,0,3,3,0,0,0,0,3,3,3,3,0,3,3,0,3,5,1,2,1,1,1,1,1,2,1,1,1,1] [2,2,2,0,0,0,0,0,0,3,3,0,3,3,3,0,3,3,3,3,0,3,5,1,2,1,1,2,1,1,1,1,1,1] purchases
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row11874 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (t : ℕ)
    (gates : ∀ c, Requested requests11874 (value (33782527,17915904) t) c → Compare P c) :
    Smaller P (value (33782527,17915904) t) := by
  obtain ⟨u0,splitu0|splitu0⟩ : ∃ u0, t=2*u0 ∨ t=2*u0+1 := ⟨t/2,by omega⟩
  · rw [splitu0] at gates ⊢
    obtain ⟨u1,splitu1|splitu1⟩ : ∃ u1, u0=2*u1 ∨ u0=2*u1+1 := ⟨u0/2,by omega⟩
    · rw [splitu1] at gates ⊢
      have sourceEq : value (33782527,17915904) (2*(2*u1))=value (33782527,71663616) u1 := by dsimp [value] <;> ring
      rw [sourceEq] at gates ⊢
      apply leaf11874_root_0_0 hp u1
      intro c hc
      simp only [allowed11874_root_0_0,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl
      · apply gates
        exact ⟨⟨33782527,71663616,2736384778,5804752896⟩,by decide +kernel,u1,rfl,rfl⟩
      · apply gates
        exact ⟨⟨33782527,71663616,11531102986,24461180928⟩,by decide +kernel,u1,rfl,rfl⟩
    · rw [splitu1] at gates ⊢
      have sourceEq : value (33782527,17915904) (2*(2*u1+1))=value (69614335,71663616) u1 := by dsimp [value] <;> ring
      rw [sourceEq] at gates ⊢
      apply leaf11874_root_0_1 hp u1
      intro c hc
      simp only [allowed11874_root_0_1,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · apply gates
        exact ⟨⟨69614335,71663616,556914682,573308928⟩,by decide +kernel,u1,rfl,rfl⟩
      · apply gates
        exact ⟨⟨69614335,71663616,4757704714,4897760256⟩,by decide +kernel,u1,rfl,rfl⟩
      · apply gates
        exact ⟨⟨69614335,71663616,190093544362,195689447424⟩,by decide +kernel,u1,rfl,rfl⟩
      · apply gates
        exact ⟨⟨69614335,71663616,2403157894282,2473901162496⟩,by decide +kernel,u1,rfl,rfl⟩
      · apply gates
        exact ⟨⟨69614335,71663616,1802368420714,1855425871872⟩,by decide +kernel,u1,rfl,rfl⟩
      · apply gates
        exact ⟨⟨69614335,71663616,95046772186,97844723712⟩,by decide +kernel,u1,rfl,rfl⟩
      · apply gates
        exact ⟨⟨69614335,71663616,337944078874,347892350976⟩,by decide +kernel,u1,rfl,rfl⟩
  · rw [splitu0] at gates ⊢
    have sourceEq : value (33782527,17915904) (2*u0+1)=value (51698431,35831808) u0 := by dsimp [value] <;> ring
    rw [sourceEq] at gates ⊢
    apply leaf11874_root_1 hp u0
    intro c hc
    simp only [allowed11874_root_1,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl
    · apply gates
      exact ⟨⟨51698431,35831808,20914249114,14495514624⟩,by decide +kernel,u0,rfl,rfl⟩
    · apply gates
      exact ⟨⟨51698431,35831808,19852197418,13759414272⟩,by decide +kernel,u0,rfl,rfl⟩
    · apply gates
      exact ⟨⟨51698431,35831808,9926098714,6879707136⟩,by decide +kernel,u0,rfl,rfl⟩

def requests11884 : List RequestRay := [
  ⟨24719599,17915904,10000146250,7247757312⟩,
  ⟨24719599,17915904,7500109690,5435817984⟩,
  ⟨24719599,17915904,5000073130,3623878656⟩
]

theorem bounds11884 : RayBounds requests11884 34522 :=
  bounds_of_checked (by decide +kernel)

def allowed11884_root : List Form := [(10000146250,7247757312),(7500109690,5435817984),(5000073130,3623878656)]

theorem leaf11884_root {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed11884_root, Compare P (value c k)) :
    Smaller P (value (24719599,17915904) k) := by
  exact fork_descent hp k allowed11884_root (24719599,17915904) (83428651,60466176) (20857162,15116544) (17598231,12754584)
    [2,2,2,2,0,0,0,0,3,0,3,2,1,2,0,0,3,3,0,3,2,1,2,0,0,3,3,0,3,2,1,2,0,0,3,3,0,3,2,1,2,0,0,3,3,0,3,5,1,2,1,1,3,0,1,2,1,2,0,0,3,3,2,0,4,2,1,2,2,2,1,1,2,1,1,1,1,2,1,2,1,2,1,1,2,0,0,0,0,3,0,3,3,3,2,2,2,1,2,0,0,3,3,3,3,0,3,3,0,3,2,1,2,0,0,3,3,0,3,3,0,3,5,1,2,1,1,1,1,1,1,2,2,2,2,1,2,1,2,1] [2,1,1,3,0] [2,2,2,1,1,1,2,1,1,3] purchases
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row11884 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (t : ℕ)
    (gates : ∀ c, Requested requests11884 (value (24719599,17915904) t) c → Compare P c) :
    Smaller P (value (24719599,17915904) t) := by
  have sourceEq : value (24719599,17915904) t=value (24719599,17915904) t := by dsimp [value] <;> ring
  rw [sourceEq] at gates ⊢
  apply leaf11884_root hp t
  intro c hc
  simp only [allowed11884_root,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · apply gates
    exact ⟨⟨24719599,17915904,10000146250,7247757312⟩,by decide +kernel,t,rfl,rfl⟩
  · apply gates
    exact ⟨⟨24719599,17915904,7500109690,5435817984⟩,by decide +kernel,t,rfl,rfl⟩
  · apply gates
    exact ⟨⟨24719599,17915904,5000073130,3623878656⟩,by decide +kernel,t,rfl,rfl⟩

def requests11931 : List RequestRay := [
  ⟨57795711,35831808,15587241706,9663676416⟩
]

theorem bounds11931 : RayBounds requests11931 34522 :=
  bounds_of_checked (by decide +kernel)

def allowed11931_root : List Form := [(15587241706,9663676416)]

theorem leaf11931_root {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed11931_root, Compare P (value c k)) :
    Smaller P (value (57795711,35831808) k) := by
  exact word_descent hp k allowed11931_root (57795711,35831808) (41145579,25509168) [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,3,0,0,3,0,0,3,3,0,0,0,0,3,0,4,2,1,2,2,1,2,1,2,1,2,1,1,1,2,1,1,1,2,2,1,1,1,1,2,1,1,2,2,1,1,3,0,3,3] purchases
    (by decide +kernel) (by decide +kernel)

theorem row11931 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (t : ℕ)
    (gates : ∀ c, Requested requests11931 (value (57795711,35831808) t) c → Compare P c) :
    Smaller P (value (57795711,35831808) t) := by
  have sourceEq : value (57795711,35831808) t=value (57795711,35831808) t := by dsimp [value] <;> ring
  rw [sourceEq] at gates ⊢
  apply leaf11931_root hp t
  intro c hc
  simp only [allowed11931_root,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · apply gates
    exact ⟨⟨57795711,35831808,15587241706,9663676416⟩,by decide +kernel,t,rfl,rfl⟩

def requests11947 : List RequestRay := [
  ⟨69138559,35831808,553108474,286654464⟩,
  ⟨69138559,35831808,787531402,408146688⟩,
  ⟨69138559,35831808,2949911866,1528823808⟩
]

theorem bounds11947 : RayBounds requests11947 34522 :=
  bounds_of_checked (by decide +kernel)

def allowed11947_root : List Form := [(553108474,286654464),(787531402,408146688),(2949911866,1528823808)]

theorem leaf11947_root {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed11947_root, Compare P (value c k)) :
    Smaller P (value (69138559,35831808) k) := by
  exact fork_descent hp k allowed11947_root (69138559,35831808) (996719431,516560652) (55373302,28697814) (55373302,28697814)
    [2,0,0,3,0,4,2,1,2,2,2,1,1,1,2,2,1,1,2,2,1] [2,0,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1] [2,0,0,3,0,3,0,0,0,3,3,3,0,3,0,3,3,3,0,3,5,1,2,1,1,2,2,1,2,2,1,2,2,1,2,1,1,2,1,1,1] purchases
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row11947 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (t : ℕ)
    (gates : ∀ c, Requested requests11947 (value (69138559,35831808) t) c → Compare P c) :
    Smaller P (value (69138559,35831808) t) := by
  have sourceEq : value (69138559,35831808) t=value (69138559,35831808) t := by dsimp [value] <;> ring
  rw [sourceEq] at gates ⊢
  apply leaf11947_root hp t
  intro c hc
  simp only [allowed11947_root,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · apply gates
    exact ⟨⟨69138559,35831808,553108474,286654464⟩,by decide +kernel,t,rfl,rfl⟩
  · apply gates
    exact ⟨⟨69138559,35831808,787531402,408146688⟩,by decide +kernel,t,rfl,rfl⟩
  · apply gates
    exact ⟨⟨69138559,35831808,2949911866,1528823808⟩,by decide +kernel,t,rfl,rfl⟩

def requests12065 : List RequestRay := [
  ⟨377973915,429981696,108856487818,123834728448⟩,
  ⟨270478491,214990848,77897805706,61917364224⟩,
  ⟨270478491,214990848,109420237450,86973087744⟩,
  ⟨270478491,214990848,41032589050,32614907904⟩,
  ⟨270478491,214990848,9737225722,7739670528⟩
]

theorem bounds12065 : RayBounds requests12065 34522 :=
  bounds_of_checked (by decide +kernel)

def allowed12065_root_0_0 : List Form := []

theorem leaf12065_root_0_0 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed12065_root_0_0, Compare P (value c k)) :
    Smaller P (value (162983067,429981696) k) := by
  exact word_descent hp k allowed12065_root_0_0 (162983067,429981696) (146850391,387420489) [2,2,1,2,2,2,2,1,2,1,2,2,2,1,1,1] purchases
    (by decide +kernel) (by decide +kernel)

def allowed12065_root_0_1 : List Form := [(108856487818,123834728448)]

theorem leaf12065_root_0_1 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed12065_root_0_1, Compare P (value c k)) :
    Smaller P (value (377973915,429981696) k) := by
  exact word_descent hp k allowed12065_root_0_1 (377973915,429981696) (340560635,387420489) [2,2,1,2,2,0,0,0,0,3,0,0,0,3,0,4,2,1,2,2,1,1,1,1,1,1,1,1,1,2,1,2,2,1,1,1,1] purchases
    (by decide +kernel) (by decide +kernel)

def allowed12065_root_1 : List Form := [(77897805706,61917364224),(109420237450,86973087744),(41032589050,32614907904),(9737225722,7739670528)]

theorem leaf12065_root_1 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed12065_root_1, Compare P (value c k)) :
    Smaller P (value (270478491,214990848) k) := by
  exact fork_descent hp k allowed12065_root_1 (270478491,214990848) (27728271681,22039921152) (144418081,114791256) (144418081,114791256)
    [2,2,1,2,2,0,0,0,0,3,0,0,0,3,0,4,2,1,2,2,1,1,1,1,1,1,1,1,1,2,1,2,2,1,1,2,0,0,0,0,3,0,3,0,3] [1,1,1,1,1,2,1,1,3,0,3] [0,3,3,3,3,0,0,0,3,3,0,3,0,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,1,2,2,2,1,2,0,0,3,3,3,3,0,0,3,0,4,2,1,2,2,2,1,1,1,1,2,5,1,2,1,1,2,2,2,2,2,1,2,1,1,1,1,1,1,3,0,3] purchases
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row12065 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (t : ℕ)
    (gates : ∀ c, Requested requests12065 (value (162983067,107495424) t) c → Compare P c) :
    Smaller P (value (162983067,107495424) t) := by
  obtain ⟨u0,splitu0|splitu0⟩ : ∃ u0, t=2*u0 ∨ t=2*u0+1 := ⟨t/2,by omega⟩
  · rw [splitu0] at gates ⊢
    obtain ⟨u1,splitu1|splitu1⟩ : ∃ u1, u0=2*u1 ∨ u0=2*u1+1 := ⟨u0/2,by omega⟩
    · rw [splitu1] at gates ⊢
      have sourceEq : value (162983067,107495424) (2*(2*u1))=value (162983067,429981696) u1 := by dsimp [value] <;> ring
      rw [sourceEq] at gates ⊢
      apply leaf12065_root_0_0 hp u1
      intro c hc
      simp only [allowed12065_root_0_0,List.not_mem_nil] at hc
    · rw [splitu1] at gates ⊢
      have sourceEq : value (162983067,107495424) (2*(2*u1+1))=value (377973915,429981696) u1 := by dsimp [value] <;> ring
      rw [sourceEq] at gates ⊢
      apply leaf12065_root_0_1 hp u1
      intro c hc
      simp only [allowed12065_root_0_1,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl
      · apply gates
        exact ⟨⟨377973915,429981696,108856487818,123834728448⟩,by decide +kernel,u1,rfl,rfl⟩
  · rw [splitu0] at gates ⊢
    have sourceEq : value (162983067,107495424) (2*u0+1)=value (270478491,214990848) u0 := by dsimp [value] <;> ring
    rw [sourceEq] at gates ⊢
    apply leaf12065_root_1 hp u0
    intro c hc
    simp only [allowed12065_root_1,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · apply gates
      exact ⟨⟨270478491,214990848,77897805706,61917364224⟩,by decide +kernel,u0,rfl,rfl⟩
    · apply gates
      exact ⟨⟨270478491,214990848,109420237450,86973087744⟩,by decide +kernel,u0,rfl,rfl⟩
    · apply gates
      exact ⟨⟨270478491,214990848,41032589050,32614907904⟩,by decide +kernel,u0,rfl,rfl⟩
    · apply gates
      exact ⟨⟨270478491,214990848,9737225722,7739670528⟩,by decide +kernel,u0,rfl,rfl⟩

def requests12066 : List RequestRay := [
  ⟨198814875,107495424,57258684298,30958682112⟩,
  ⟨198814875,107495424,4468289338,2415919104⟩
]

theorem bounds12066 : RayBounds requests12066 34522 :=
  bounds_of_checked (by decide +kernel)

def allowed12066_root : List Form := [(57258684298,30958682112),(4468289338,2415919104)]

theorem leaf12066_root {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed12066_root, Compare P (value c k)) :
    Smaller P (value (198814875,107495424) k) := by
  exact fork_descent hp k allowed12066_root (198814875,107495424) (558536167,301989888) (139634041,75497472) (149111157,80621568)
    [2,2,1,2,2,0,0,0,0,3,0,0,0,3,0,4,2,1,2,2,1,1,3,0,1,2,1,1,3,0,1,2,1,1,3,0,1,3,3,2,2,2,1,1,3,0,3,3,0,3,3,2,2,1,2,0,0,3,3,3,0,0,0,0,3,0,3,0,3,3,3,0,3,5,1,2,1,1,3,0,1] [2,2,1,1,3,0,3] [2,2,2,2,1,1,2,2,1,1,2,1,2,1,1,3] purchases
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row12066 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (t : ℕ)
    (gates : ∀ c, Requested requests12066 (value (198814875,107495424) t) c → Compare P c) :
    Smaller P (value (198814875,107495424) t) := by
  have sourceEq : value (198814875,107495424) t=value (198814875,107495424) t := by dsimp [value] <;> ring
  rw [sourceEq] at gates ⊢
  apply leaf12066_root hp t
  intro c hc
  simp only [allowed12066_root,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · apply gates
    exact ⟨⟨198814875,107495424,57258684298,30958682112⟩,by decide +kernel,t,rfl,rfl⟩
  · apply gates
    exact ⟨⟨198814875,107495424,4468289338,2415919104⟩,by decide +kernel,t,rfl,rfl⟩

def requests12067 : List RequestRay := [
  ⟨187537179,214990848,54010707850,61917364224⟩,
  ⟨295032603,214990848,79568957818,57982058496⟩,
  ⟨295032603,214990848,100704462202,73383542784⟩,
  ⟨295032603,214990848,67136308138,48922361856⟩
]

theorem bounds12067 : RayBounds requests12067 34522 :=
  bounds_of_checked (by decide +kernel)

def allowed12067_root_0 : List Form := [(54010707850,61917364224)]

theorem leaf12067_root_0 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed12067_root_0, Compare P (value c k)) :
    Smaller P (value (187537179,214990848) k) := by
  exact fork_descent hp k allowed12067_root_0 (187537179,214990848) (225298725,258280326) (112649362,129140163) (178013807,204073344)
    [2,2,1,2,2,0,0,0,0,3,0,0,0,3,0,4,2,1,2,2,1,1,1,1,1,1,1,1,2,1,2,2,1,1,3,0,1,2,1,1,3,0,1] [] [0,3,3,3,3] purchases
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def allowed12067_root_1 : List Form := [(79568957818,57982058496),(100704462202,73383542784),(67136308138,48922361856)]

theorem leaf12067_root_1 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed12067_root_1, Compare P (value c k)) :
    Smaller P (value (295032603,214990848) k) := by
  exact fork_descent hp k allowed12067_root_1 (295032603,214990848) (6721211513,4897760256) (248933759,181398528) (221274453,161243136)
    [2,2,1,2,2,2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,0,0,0,3,0,3,3,3,2,2,2,1,2,0,0,3,3,3,3,0,3,0,3,3,3,0,0,3,0,4,2,1,2,2,2,1,1,2,1,2,2,2,1,1,2,1,2,1,2,2,1,1,1,2,1,1,3,0,1,2,2,2,2,1,1,3,0,3,3,3,0,3,3,0,3] [1,1,3,3,3] [2,2,1,1,3,0,3,0,0,3,3,0,0,3,0,3,3,3,0,0,3,0,4,2,1,2,2,2,1,1,2,1,2,1,1,1,1,1,2,1,2,2,0,0,0,0,3,0,3,0,3,3,3,0,0,3,3,0,3,3,0,3,5,1,2,1,1,1,1,1,1,2,2,1,2,1,1,3] purchases
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row12067 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (t : ℕ)
    (gates : ∀ c, Requested requests12067 (value (187537179,107495424) t) c → Compare P c) :
    Smaller P (value (187537179,107495424) t) := by
  obtain ⟨u0,splitu0|splitu0⟩ : ∃ u0, t=2*u0 ∨ t=2*u0+1 := ⟨t/2,by omega⟩
  · rw [splitu0] at gates ⊢
    have sourceEq : value (187537179,107495424) (2*u0)=value (187537179,214990848) u0 := by dsimp [value] <;> ring
    rw [sourceEq] at gates ⊢
    apply leaf12067_root_0 hp u0
    intro c hc
    simp only [allowed12067_root_0,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl
    · apply gates
      exact ⟨⟨187537179,214990848,54010707850,61917364224⟩,by decide +kernel,u0,rfl,rfl⟩
  · rw [splitu0] at gates ⊢
    have sourceEq : value (187537179,107495424) (2*u0+1)=value (295032603,214990848) u0 := by dsimp [value] <;> ring
    rw [sourceEq] at gates ⊢
    apply leaf12067_root_1 hp u0
    intro c hc
    simp only [allowed12067_root_1,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl
    · apply gates
      exact ⟨⟨295032603,214990848,79568957818,57982058496⟩,by decide +kernel,u0,rfl,rfl⟩
    · apply gates
      exact ⟨⟨295032603,214990848,100704462202,73383542784⟩,by decide +kernel,u0,rfl,rfl⟩
    · apply gates
      exact ⟨⟨295032603,214990848,67136308138,48922361856⟩,by decide +kernel,u0,rfl,rfl⟩

def requests12068 : List RequestRay := [
  ⟨113994523,107495424,4323347866,4076863488⟩,
  ⟨113994523,107495424,6925167370,6530347008⟩,
  ⟨113994523,107495424,5764463866,5435817984⟩
]

theorem bounds12068 : RayBounds requests12068 34522 :=
  bounds_of_checked (by decide +kernel)

def allowed12068_root : List Form := [(4323347866,4076863488),(6925167370,6530347008),(5764463866,5435817984)]

theorem leaf12068_root {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed12068_root, Compare P (value c k)) :
    Smaller P (value (113994523,107495424) k) := by
  exact fork_descent hp k allowed12068_root (113994523,107495424) (273895779,258280326) (101328465,95551488) (81154305,76527504)
    [2,2,1,2,2,2,2,2,2,2,1,2,1,1,3,0,1] [0,0,0,3,0,0,0,0,3,0,0,3,0,0,3,3,0,0,3,3,3,3,0,3,5,1,2,1,1,2,1,1,2,1,1,3,0,3] [2,2,0,0,0,0,3,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,2,0,0,3,0,0,3,0,3,3,3,0,3,0,0,0,0,0,3,3,3,0,3,5,1,2,1,1,2,2,2,2,1,2,2,1,1,2,1,1,1,2,1,2,1,2,2,1,1,3,0,3] purchases
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row12068 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (t : ℕ)
    (gates : ∀ c, Requested requests12068 (value (113994523,107495424) t) c → Compare P c) :
    Smaller P (value (113994523,107495424) t) := by
  have sourceEq : value (113994523,107495424) t=value (113994523,107495424) t := by dsimp [value] <;> ring
  rw [sourceEq] at gates ⊢
  apply leaf12068_root hp t
  intro c hc
  simp only [allowed12068_root,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  · apply gates
    exact ⟨⟨113994523,107495424,4323347866,4076863488⟩,by decide +kernel,t,rfl,rfl⟩
  · apply gates
    exact ⟨⟨113994523,107495424,6925167370,6530347008⟩,by decide +kernel,t,rfl,rfl⟩
  · apply gates
    exact ⟨⟨113994523,107495424,5764463866,5435817984⟩,by decide +kernel,t,rfl,rfl⟩

def requests12069 : List RequestRay := [
  ⟨187759743,107495424,25318976410,14495514624⟩,
  ⟨187759743,107495424,28483848442,16307453952⟩
]

theorem bounds12069 : RayBounds requests12069 34522 :=
  bounds_of_checked (by decide +kernel)

def allowed12069_root : List Form := [(25318976410,14495514624),(28483848442,16307453952)]

theorem leaf12069_root {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed12069_root, Compare P (value c k)) :
    Smaller P (value (187759743,107495424) k) := by
  exact word_descent hp k allowed12069_root (187759743,107495424) (158422283,90699264) [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,3,0,0,3,0,3,0,0,3,0,0,3,0,4,2,1,2,2,2,2,1,1,2,1,1,2,2,2,1,2,1,2,1,1,1,1,1,1,2,1,1,3,0,0,0,0,0,3,3,3,3,0,3,0,0,0,0,0,0,0,3,3,3,0,3,5,1,2,1,1,2,2,2,2,1,2,1,1,1,2,1,1,1,1,3] purchases
    (by decide +kernel) (by decide +kernel)

theorem row12069 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (t : ℕ)
    (gates : ∀ c, Requested requests12069 (value (187759743,107495424) t) c → Compare P c) :
    Smaller P (value (187759743,107495424) t) := by
  have sourceEq : value (187759743,107495424) t=value (187759743,107495424) t := by dsimp [value] <;> ring
  rw [sourceEq] at gates ⊢
  apply leaf12069_root hp t
  intro c hc
  simp only [allowed12069_root,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · apply gates
    exact ⟨⟨187759743,107495424,25318976410,14495514624⟩,by decide +kernel,t,rfl,rfl⟩
  · apply gates
    exact ⟨⟨187759743,107495424,28483848442,16307453952⟩,by decide +kernel,t,rfl,rfl⟩

def requests12120 : List RequestRay := [
  ⟨515286811,429981696,87942282634,73383542784⟩
]

theorem bounds12120 : RayBounds requests12120 34522 :=
  bounds_of_checked (by decide +kernel)

def allowed12120_root : List Form := [(87942282634,73383542784)]

theorem leaf12120_root {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed12120_root, Compare P (value c k)) :
    Smaller P (value (515286811,429981696) k) := by
  exact word_descent hp k allowed12120_root (515286811,429981696) (386465109,322486272) [2,2,1,2,2,2,2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,0,0,0,3,0,0,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,1,1,2,1,1,3] purchases
    (by decide +kernel) (by decide +kernel)

theorem row12120 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (t : ℕ)
    (gates : ∀ c, Requested requests12120 (value (515286811,429981696) t) c → Compare P c) :
    Smaller P (value (515286811,429981696) t) := by
  have sourceEq : value (515286811,429981696) t=value (515286811,429981696) t := by dsimp [value] <;> ring
  rw [sourceEq] at gates ⊢
  apply leaf12120_root hp t
  intro c hc
  simp only [allowed12120_root,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · apply gates
    exact ⟨⟨515286811,429981696,87942282634,73383542784⟩,by decide +kernel,t,rfl,rfl⟩

def requests12142 : List RequestRay := [
  ⟨649020543,429981696,175037902570,115964116992⟩
]

theorem bounds12142 : RayBounds requests12142 34522 :=
  bounds_of_checked (by decide +kernel)

def allowed12142_root : List Form := [(175037902570,115964116992)]

theorem leaf12142_root {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed12142_root, Compare P (value c k)) :
    Smaller P (value (649020543,429981696) k) := by
  exact word_descent hp k allowed12142_root (649020543,429981696) (389852031,258280326) [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,3,0,0,3,0,0,3,3,0,0,0,0,3,0,4,2,1,2,2,1,2,1,2,1,2,1,1,1,2,1,1,1,2,2,1,1,1,1,2,1,1,2,2,1,2,1,1,3] purchases
    (by decide +kernel) (by decide +kernel)

theorem row12142 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (t : ℕ)
    (gates : ∀ c, Requested requests12142 (value (649020543,429981696) t) c → Compare P c) :
    Smaller P (value (649020543,429981696) t) := by
  have sourceEq : value (649020543,429981696) t=value (649020543,429981696) t := by dsimp [value] <;> ring
  rw [sourceEq] at gates ⊢
  apply leaf12142_root hp t
  intro c hc
  simp only [allowed12142_root,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · apply gates
    exact ⟨⟨649020543,429981696,175037902570,115964116992⟩,by decide +kernel,t,rfl,rfl⟩

def requests12144 : List RequestRay := [
  ⟨792347775,429981696,213692608234,115964116992⟩
]

theorem bounds12144 : RayBounds requests12144 34522 :=
  bounds_of_checked (by decide +kernel)

def allowed12144_root : List Form := [(213692608234,115964116992)]

theorem leaf12144_root {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed12144_root, Compare P (value c k)) :
    Smaller P (value (792347775,429981696) k) := by
  exact word_descent hp k allowed12144_root (792347775,429981696) (475945473,258280326) [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,3,0,0,3,0,0,3,3,0,0,0,0,3,0,4,2,1,2,2,1,2,1,2,1,2,1,1,1,2,1,1,1,2,2,1,1,1,1,2,1,1,2,2,1,2,1,1,3] purchases
    (by decide +kernel) (by decide +kernel)

theorem row12144 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (t : ℕ)
    (gates : ∀ c, Requested requests12144 (value (792347775,429981696) t) c → Compare P c) :
    Smaller P (value (792347775,429981696) t) := by
  have sourceEq : value (792347775,429981696) t=value (792347775,429981696) t := by dsimp [value] <;> ring
  rw [sourceEq] at gates ⊢
  apply leaf12144_root hp t
  intro c hc
  simp only [allowed12144_root,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · apply gates
    exact ⟨⟨792347775,429981696,213692608234,115964116992⟩,by decide +kernel,t,rfl,rfl⟩

def requests12155 : List RequestRay := [
  ⟨772171903,429981696,58570668874,32614907904⟩
]

theorem bounds12155 : RayBounds requests12155 34522 :=
  bounds_of_checked (by decide +kernel)

def allowed12155_root : List Form := [(58570668874,32614907904)]

theorem leaf12155_root {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed12155_root, Compare P (value c k)) :
    Smaller P (value (772171903,429981696) k) := by
  exact word_descent hp k allowed12155_root (772171903,429981696) (488640033,272097792) [2,2,2,2,2,2,2,1,2,1,1,2,2,2,1,2,0,0,3,3,3,3,0,0,3,0,0,3,0,0,3,0,3,3,0,0,3,0,0,3,3,0,3,5,1,2,1,1,1,2,2,2,2,1,1,1,2,1,2,1,2,1,1,3] purchases
    (by decide +kernel) (by decide +kernel)

theorem row12155 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (t : ℕ)
    (gates : ∀ c, Requested requests12155 (value (772171903,429981696) t) c → Compare P c) :
    Smaller P (value (772171903,429981696) t) := by
  have sourceEq : value (772171903,429981696) t=value (772171903,429981696) t := by dsimp [value] <;> ring
  rw [sourceEq] at gates ⊢
  apply leaf12155_root hp t
  intro c hc
  simp only [allowed12155_root,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · apply gates
    exact ⟨⟨772171903,429981696,58570668874,32614907904⟩,by decide +kernel,t,rfl,rfl⟩

def requests12156 : List RequestRay := [
  ⟨485517439,429981696,36827396938,32614907904⟩
]

theorem bounds12156 : RayBounds requests12156 34522 :=
  bounds_of_checked (by decide +kernel)

def allowed12156_root : List Form := [(36827396938,32614907904)]

theorem leaf12156_root {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed12156_root, Compare P (value c k)) :
    Smaller P (value (485517439,429981696) k) := by
  exact word_descent hp k allowed12156_root (485517439,429981696) (307241505,272097792) [2,2,2,2,2,2,2,1,2,1,1,2,2,2,1,2,0,0,3,3,3,3,0,0,3,0,0,3,0,0,3,0,3,3,0,0,3,0,0,3,3,0,3,5,1,2,1,1,1,2,2,2,2,1,1,1,2,1,2,1,2,1,1,3] purchases
    (by decide +kernel) (by decide +kernel)

theorem row12156 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (t : ℕ)
    (gates : ∀ c, Requested requests12156 (value (485517439,429981696) t) c → Compare P c) :
    Smaller P (value (485517439,429981696) t) := by
  have sourceEq : value (485517439,429981696) t=value (485517439,429981696) t := by dsimp [value] <;> ring
  rw [sourceEq] at gates ⊢
  apply leaf12156_root hp t
  intro c hc
  simp only [allowed12156_root,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · apply gates
    exact ⟨⟨485517439,429981696,36827396938,32614907904⟩,by decide +kernel,t,rfl,rfl⟩

def requests12175 : List RequestRay := [
  ⟨2384852095,1289945088,90447723946,48922361856⟩
]

theorem bounds12175 : RayBounds requests12175 34522 :=
  bounds_of_checked (by decide +kernel)

def allowed12175_root : List Form := [(90447723946,48922361856)]

theorem leaf12175_root {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed12175_root, Compare P (value c k)) :
    Smaller P (value (2384852095,1289945088) k) := by
  exact word_descent hp k allowed12175_root (2384852095,1289945088) (1413245686,764411904) [2,2,2,2,2,2,2,1,2,1,2,1,2,1,1,2,0,0,0,0,3,0,3,3,0,0,3,3,0,0,3,3,0,0,0,3,3,0,3,3,0,3,5,1,2,1,1,1,1,1,1,3,0] purchases
    (by decide +kernel) (by decide +kernel)

theorem row12175 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (t : ℕ)
    (gates : ∀ c, Requested requests12175 (value (2384852095,1289945088) t) c → Compare P c) :
    Smaller P (value (2384852095,1289945088) t) := by
  have sourceEq : value (2384852095,1289945088) t=value (2384852095,1289945088) t := by dsimp [value] <;> ring
  rw [sourceEq] at gates ⊢
  apply leaf12175_root hp t
  intro c hc
  simp only [allowed12175_root,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · apply gates
    exact ⟨⟨2384852095,1289945088,90447723946,48922361856⟩,by decide +kernel,t,rfl,rfl⟩

def requests12176 : List RequestRay := [
  ⟨1661904667,1289945088,283631730058,220150628352⟩
]

theorem bounds12176 : RayBounds requests12176 34522 :=
  bounds_of_checked (by decide +kernel)

def allowed12176_root : List Form := [(283631730058,220150628352)]

theorem leaf12176_root {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (k : ℕ)
    (purchases : ∀ c ∈ allowed12176_root, Compare P (value c k)) :
    Smaller P (value (1661904667,1289945088) k) := by
  exact word_descent hp k allowed12176_root (1661904667,1289945088) (1246428501,967458816) [2,2,1,2,2,2,2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,3,0,0,0,0,3,0,0,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,1,1,2,1,1,3] purchases
    (by decide +kernel) (by decide +kernel)

theorem row12176 {P : ℕ → Prop} (hp : ∀ n, P n  ↔  P (shortcutStep n)) (t : ℕ)
    (gates : ∀ c, Requested requests12176 (value (1661904667,1289945088) t) c → Compare P c) :
    Smaller P (value (1661904667,1289945088) t) := by
  have sourceEq : value (1661904667,1289945088) t=value (1661904667,1289945088) t := by dsimp [value] <;> ring
  rw [sourceEq] at gates ⊢
  apply leaf12176_root hp t
  intro c hc
  simp only [allowed12176_root,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl
  · apply gates
    exact ⟨⟨1661904667,1289945088,283631730058,220150628352⟩,by decide +kernel,t,rfl,rfl⟩

#print axioms row11852
#print axioms row11856
#print axioms row11862
#print axioms row11865
#print axioms row11874
#print axioms row11884
#print axioms row11931
#print axioms row11947
#print axioms row12065
#print axioms row12066
#print axioms row12067
#print axioms row12068
#print axioms row12069
#print axioms row12120
#print axioms row12142
#print axioms row12144
#print axioms row12155
#print axioms row12156
#print axioms row12175
#print axioms row12176
end CollatzConjecture.TriplingOneFamilyTargetedLocalSources
