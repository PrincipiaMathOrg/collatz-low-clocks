import Mathlib.Tactic.Ring
/-! The second raw discount in the clock-two test is one affine family.
On its full unsplit parameter, all ordinary forward/inverse paths from 9B−1
have a common forward point. At a reverse state with slope 3^e k, the
quantity 2^e k doubles on D and is invariant on I. This gives a finite exact
first-purchase test for paths of any length. -/
namespace CollatzConjecture.TriplingRawHalfFirstGate
abbrev Form := ℕ × ℕ
abbrev base : ℕ := 44323773706
abbrev stride : ℕ := 78364164096
def forward (x : Form) : Option Form :=
  if x.2%2=0 then
    if x.1%2=0 then some (x.1/2,x.2/2)
    else some ((3*x.1+1)/2,3*x.2/2)
  else none
inductive Run : Form → Form → Prop where
  | nil (x) : Run x x
  | cons {x y z} : forward x=some y → Run y z → Run x z
private theorem Run.append {x y z} (h : Run x y) (k : Run y z) : Run x z := by
  induction h with
  | nil => exact k
  | cons step _ ih => exact .cons step (ih k)
inductive Ordinary (x : Form) : Form → Prop where
  | start : Ordinary x x
  | next {y z} : Ordinary x y → forward y=some z → Ordinary x z
  | prev {y z} : Ordinary x y → forward z=some y → Ordinary x z
theorem common {x y : Form} (path : Ordinary x y) : ∃ z, Run x z ∧ Run y z := by
  induction path with
  | start => exact ⟨_,.nil _,.nil _⟩
  | prev _ fy ih =>
    obtain ⟨z,l,r⟩ := ih
    exact ⟨z,l,.cons fy r⟩
  | next _ fy ih =>
    obtain ⟨z,l,r⟩ := ih
    cases r with
    | nil => exact ⟨_,l.append (.cons fy (.nil _)),.nil _⟩
    | cons h rest =>
      have eq := Option.some.inj (fy.symm.trans h)
      subst_vars
      exact ⟨_,l,rest⟩

abbrev gates : List Form := [
  (44323773706,78364164096), (84145914145,148769467776),
  (63109435609,111577100832), (42072957073,74384733888),
  (47332076707,83682825624), (31554717805,55788550416)]
def Safe (x : Form) : Prop :=
  stride < 38*x.2 ∧
    ((x.1%9=1 ∧ x.2%9=0 ∧ x.2 ≤ 2*stride) → x ∈ gates) ∧
    ((x.1%81=8 ∧ x.2%81=0 ∧ x.2 ≤ 18*stride) → ((x.1+1)/9,x.2/9) ∈ gates)
instance (x : Form) : Decidable (Safe x) := by unfold Safe;infer_instance

private theorem expensive {s : ℕ} (large : 18*stride < s) (a : ℕ) : Safe (a,s) := by
  unfold Safe;dsimp only
  exact ⟨by omega,by rintro ⟨_,_,cheap⟩;omega,by rintro ⟨_,_,cheap⟩;omega⟩

private def ap (a e k : ℕ) : Form := (a,3^e*k)
private theorem pred {a e k : ℕ} (unc : k%3≠0) {y : Form} (edge : forward y=some (ap a e k)) :
    y=ap (2*a) e (2*k) ∨
      ∃ t, e=t+1 ∧ a%3=2 ∧ y=ap ((2*a-1)/3) t (2*k) := by
  obtain ⟨b,s⟩ := y
  unfold forward at edge
  dsimp only at edge
  split at edge
  next even =>
    split at edge
    next ev =>
      have w := Option.some.inj edge
      have l := congrArg Prod.fst w
      have r := congrArg Prod.snd w
      dsimp [ap] at l r
      left;unfold ap;congr 1
      · omega
      · rw [show 3^e*(2*k)=2*(3^e*k) by ring];omega
    next od =>
      have w := Option.some.inj edge
      have l := congrArg Prod.fst w
      have r := congrArg Prod.snd w
      dsimp [ap] at l r
      have id : 3*s=2*(3^e*k) := by omega
      cases e with
      | zero => simp only [pow_zero,one_mul] at id;omega
      | succ t =>
        right;refine ⟨t,rfl,by omega,?_⟩
        unfold ap
        congr 1
        · omega
        · rw [pow_succ] at id
          have z : 2*(3^t*3*k)=3*(3^t*(2*k)) := by ring
          rw [z] at id;omega
  next => contradiction

inductive Back : Form → Form → Prop where
  | nil (x) : Back x x
  | cons {x t y} : forward t=some x → Back t y → Back x y
private theorem Back.append {x y z} (p : Back x y) (q : Back y z) : Back x z := by
  induction p with
  | nil => exact q
  | cons e _ ih => exact .cons e (ih q)
private theorem Run.backward {x y} (p : Run x y) : Back y x := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact ih.append (.cons e (.nil _))
private theorem pruned {x y : Form} (p : Back x y) :
    ∀ {a e k}, x=ap a e k → k%3≠0 → 18*stride < 2^e*k → Safe y := by
  induction p with
  | nil x =>
    rintro a e k rfl _ cut
    apply expensive
    exact cut.trans_le (Nat.mul_le_mul_right k (Nat.pow_le_pow_left (by decide : 2 ≤ 3) e))
  | cons step _ ih =>
    rintro a e k rfl unc cut
    rcases pred unc step with hd | ⟨t,rfl,_,hi⟩
    · apply ih hd (by omega)
      rw [show 2^e*(2*k)=2*(2^e*k) by ring];omega
    · apply ih hi (by omega)
      simpa only [pow_succ,Nat.mul_assoc] using cut

private def scan (fuel a e k : ℕ) : Bool :=
  if 18*stride < 2^e*k then true else
  match fuel with
  | 0 => false
  | n+1 => decide (Safe (ap a e k)) && scan n (2*a) e (2*k) &&
      (match e with
      | 0 => true
      | t+1 => if a%3=2 then scan n ((2*a-1)/3) t (2*k) else true)

private theorem scan_sound (n a e k : ℕ) (h : scan n a e k=true)
    (unc : k%3≠0) {y : Form} (p : Back (ap a e k) y) : Safe y := by
  induction n generalizing a e k y with
  | zero =>
    by_cases z : 18*stride < 2^e*k
    · exact pruned p rfl unc z
    · simp [scan,z] at h
  | succ n ih =>
    by_cases z : 18*stride < 2^e*k
    · exact pruned p rfl unc z
    · simp only [scan,if_neg z,Bool.and_eq_true,decide_eq_true_eq] at h
      cases p with
      | nil => exact h.1.1
      | cons q r =>
        rcases pred unc q with hd | ⟨t,rfl,co,hi⟩
        · exact ih _ _ _ h.1.2 (by omega) (hd ▸ r)
        · exact ih _ _ _ (by simpa only [if_pos co] using h.2) (by omega) (hi ▸ r)

set_option maxRecDepth 30000
set_option maxHeartbeats 200000000
private abbrev Record := ℕ × ℕ × ℕ
private def records : List Record := [(398913963353,16,16384),
  (598370945030,17,8192),
  (299185472515,17,4096),
  (448778208773,18,2048),
  (673167313160,19,1024),
  (336583656580,19,512),
  (168291828290,19,256),
  (84145914145,19,128),
  (126218871218,20,64),
  (63109435609,20,32),
  (94664153414,21,16),
  (47332076707,21,8),
  (70998115061,22,4),
  (106497172592,23,2),
  (53248586296,23,1)]
private def view (r : Record) := ap r.1 r.2.1 r.2.2
private def points := records.map view
private theorem orbitClosed : ∀ x∈points, (forward x).all (fun z => decide (z∈points))=true := by decide +kernel
private theorem checked : ∀ r∈records, r.2.2%3≠0 ∧ scan 41 r.1 r.2.1 r.2.2=true := by decide +kernel
private theorem reaches {x y : Form} (p : Run x y) (hx : x∈points) : y∈points := by
  induction p with
  | nil => exact hx
  | cons s _ ih =>
    have c := orbitClosed _ hx
    rw [s] at c
    exact ih (of_decide_eq_true c)

theorem all_lengths {y : Form} (p : Ordinary (9*base-1,9*stride) y) : Safe y := by
  obtain ⟨w,a,b⟩ := common p
  have h := reaches a (by decide +kernel)
  obtain ⟨r,mem,eq⟩ := List.mem_map.mp h
  rcases r with ⟨x,e,k⟩
  subst w
  obtain ⟨unc,ok⟩ := checked _ mem
  exact scan_sound _ _ _ _ ok unc b.backward
#print axioms all_lengths

def value (z : Form) (k : ℕ) := z.1+z.2*k
abbrev B (k : ℕ) := base+stride*k
private theorem slope_le {a s b t : ℕ} (h : ∀ k, a+s*k ≤ b+t*k) : s ≤ t := by
  by_contra! wrong
  have upper := h (b+1)
  have lower := Nat.mul_le_mul_right (b+1) (show t+1 ≤ s by omega)
  rw [Nat.add_mul,one_mul] at lower
  omega
private theorem raw_slope {V : ℕ → ℕ} {z : Form} (floor : ∀ n, n ≤ 2*V n+1)
    (cheap : ∀ k,V (value z k) < B k) : z.2 ≤ 2*stride := by
  apply slope_le (a:=z.1) (b:=2*base)
  intro k
  have h := floor (value z k)
  have c := cheap k
  unfold value B at *
  rw [Nat.mul_assoc]
  omega

private theorem listed {V : ℕ → ℕ}
    (own : ∀ k,V (B k)=B k) (oddFloor : ∀ n,n%2=1 → n ≤ V n)
    (mask : ∀ n,n%4=1 → 152*n ≤ V n) {x : Form} (hit : x∈gates) (k : ℕ) :
    B k ≤ V (value x k) := by
  simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (own k).symm.le
  all_goals first
    | exact (by dsimp [B,value,base,stride];omega : B k ≤ value _ k).trans (oddFloor _ (by dsimp [value];omega))
    | exact (by dsimp [B,value,base,stride];omega : B k ≤ 152*value _ k).trans (mask _ (by dsimp [value];omega))

/-- On the entire unsplit half class, no finite ordinary prefix can reach
a universal 38-interval donor or a uniformly affordable first purchase in
either direction. The assumptions also cover the half-price cut on even
5450 mod 8192. -/
theorem no_uniform_first_gate {V : ℕ→ℕ}
    (floor : ∀ n,n ≤ 2*V n+1) (own : ∀ k,V (B k)=B k)
    (oddFloor : ∀ n,n%2=1 → n ≤ V n) (mask : ∀ n,n%4=1 → 152*n ≤ V n)
    {x : Form} (p : Ordinary (9*base-1,9*stride) x) :
    (¬∀ k,38*value x k < V (B k)) ∧
    (x.1%9=1 → x.2%9=0 → ¬∀ k,V (value x k) < V (B k)) ∧
    (x.1%81=8 → x.2%81=0 → ¬∀ k,V (value ((x.1+1)/9,x.2/9) k) < V (B k)) := by
  have safe := all_lengths p
  constructor
  · intro donor
    have pay : ∀ k,38*x.1+(38*x.2)*k ≤ base+stride*k := by
      intro k
      have h := donor k
      rw [own] at h
      simpa only [value,B,Nat.mul_add,Nat.mul_assoc] using h.le
    exact (not_le_of_gt safe.1) (slope_le pay)
  constructor
  · intro admit step cheap
    have less : ∀ k,V (value x k) < B k := fun k => (own k) ▸ cheap k
    have hit := safe.2.1 ⟨admit,step,raw_slope floor less⟩
    exact (not_lt_of_ge (listed own oddFloor mask hit 0)) (less 0)
  · intro admit step cheap
    let c : Form := ((x.1+1)/9,x.2/9)
    have less : ∀ k,V (value c k) < B k := fun k => (own k) ▸ cheap k
    have small := raw_slope floor less
    change x.2/9 ≤ 2*stride at small
    have hit := safe.2.2 ⟨admit,step,by omega⟩
    exact (not_lt_of_ge (listed own oddFloor mask hit 0)) (less 0)
#print axioms no_uniform_first_gate

def discount (prior : ℕ→ℕ) (n : ℕ) : ℕ :=
  let raw := if n%1099511627776=1099511627768 ∨ n%78364164096=44323773706 then n else prior n
  if n%8192=5450 then min (n/2) raw else raw
private theorem discount_half (V : ℕ→ℕ) (k : ℕ) : discount V (B k)=B k := by
  have marked : B k%78364164096=44323773706 := by dsimp [B,base,stride];omega
  have other : B k%8192≠5450 := by dsimp [B,base,stride];omega
  simp [discount,marked,other]
private theorem discount_odd (V : ℕ→ℕ) {n : ℕ} (odd : n%2=1) : discount V n=V n := by
  have a : n%1099511627776≠1099511627768 := by omega
  have b : n%78364164096≠44323773706 := by omega
  have c : n%8192≠5450 := by omega
  simp [discount,a,b,c]
private theorem discount_floor {V : ℕ→ℕ} (room : ∀ n,n ≤ V n) (n : ℕ) :
    n ≤ 2*discount V n+1 := by
  have f := room n
  dsimp only [discount]
  split_ifs <;> omega

theorem at_discount {V : ℕ→ℕ} (room : ∀ n,n ≤ V n)
    (selected : ∀ n,n%4=1 → 152*n ≤ V n)
    {x : Form} (p : Ordinary (9*base-1,9*stride) x) :
    (¬∀ k,38*value x k < discount V (B k)) ∧
    (x.1%9=1 → x.2%9=0 → ¬∀ k,discount V (value x k) < discount V (B k)) ∧
    (x.1%81=8 → x.2%81=0 → ¬∀ k,discount V (value ((x.1+1)/9,x.2/9) k) < discount V (B k)) :=
  no_uniform_first_gate (discount_floor room) (discount_half V)
    (fun n o => (discount_odd V o) ▸ room n)
    (fun n m => (discount_odd V (show n%2=1 by omega)) ▸ selected n m) p
#print axioms at_discount
end CollatzConjecture.TriplingRawHalfFirstGate
