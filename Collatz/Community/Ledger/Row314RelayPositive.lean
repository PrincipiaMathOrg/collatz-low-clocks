import Collatz.Community.Ledger.Row314RelayStock

/-! Positive levels from nine progressions in row 532. Only one
orientation at the buyers is used for the implication theorems. -/
namespace CollatzConjecture.Row314RelayPositive
open Row314RelayInterval (Contact contact)
open ThreeHeightSixGateCertificates (Form value upper)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)

set_option maxRecDepth 55000
set_option maxHeartbeats 32000000
set_option exponentiation.threshold 8192
variable {P : ℕ → Prop} {x y z n m e t k j : ℕ}

def points : List (ℕ × ℕ) := [(980,1024),(20,16777216),(4020,268435456),(3,262144),(2130,67108864),(24,262144),(12820,134217728),(50,524288),(12,131072)]

def Service (t : ℕ) := ∃ a∈points, t%a.2=a.1
def B (t : ℕ) := 532+576*t
def Law (P : ℕ → Prop) := ∀ t, Service t → P (B t) → P (9*B t-1)
def Full (P : ℕ → Prop) := ∀ t, Service t → Q P (B t)

def buy (r m : ℕ) : Form := ⟨532+576*r,576*m⟩

def Check (r m h : ℕ) (lo hi : Form) : Prop :=
  (∃ a∈points,r%a.2=a.1 ∧ a.2 ∣ m) ∧
  Contact (buy r m) lo h 0 ∧ Contact (upper (buy r m)) hi h 0
instance (r m h : ℕ) (lo hi : Form) : Decidable (Check r m h lo hi) := by
  unfold Check
  infer_instance

theorem apply_gate (i : Inv P) (H : Law P) (r m h : ℕ) (lo hi : Form)
    (ok : Check r m h lo hi) (x : ℕ) :
    P (value lo x) → P (value hi x) := by
  obtain ⟨⟨a,mem,eq,dv⟩,c,d⟩:=ok
  have good : Service (r+m*x) := by
    obtain ⟨w,rfl⟩:=dv
    exact ⟨a,mem,by rw [Nat.mul_assoc,Nat.add_mul_mod_self_left];exact eq⟩
  have l:=contact i c x
  have u:=contact i d x
  rw [upper_value (buy r m) x (by simp [buy])] at u
  have b : value (buy r m) x=B (r+m*x) := by
    simp only [value,buy,B,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [b] at l u
  exact fun p => u.mp (H _ good (l.mpr p))

theorem low (i : Inv P) (H : Law P) (x : ℕ) :
    P (2096+2187*x) → P (2095+2187*x) :=
  apply_gate i H 980 1024 16 ⟨2096,2187⟩ ⟨2095,2187⟩ (by decide +kernel) x

theorem rise (i : Inv P) (H : Law P) (x : ℕ) :
    P (1+1594323*x) → P (2+4782969*x) :=
  apply_gate i H 12 33554432 31 ⟨1,1594323⟩ ⟨2,4782969⟩ (by decide +kernel) x

theorem turn (i : Inv P) (H : Law P) (x : ℕ) :
    P (2+4782969*x) → P (1+4782969*x) :=
  apply_gate i H 12 67108864 32 ⟨2,4782969⟩ ⟨1,4782969⟩ (by decide +kernel) x

theorem entry (i : Inv P) (H : Law P) (x : ℕ) (p : P (1+19683*x)) :
    P (2+4782969*x) := by
  have p1 := apply_gate i H 3 262144 24 ⟨1,19683⟩ ⟨1937,129140163⟩ (by decide +kernel) x p
  have p2 := apply_gate i H 4020 268435456 34 ⟨1937,129140163⟩ ⟨215,14348907⟩ (by decide +kernel) x p1
  have p3 := apply_gate i H 2004 134217728 33 ⟨215,14348907⟩ ⟨8,531441⟩ (by decide +kernel) x p2
  have p4 := apply_gate i H 12 1048576 26 ⟨8,531441⟩ ⟨20,1594323⟩ (by decide +kernel) x p3
  have p5 := apply_gate i H 12 1179648 23 ⟨20,1594323⟩ ⟨53,4782969⟩ (by decide +kernel) x p4
  have p6 := apply_gate i H 50 4718592 25 ⟨53,4782969⟩ ⟨155,14348907⟩ (by decide +kernel) x p5
  have p7 := apply_gate i H 12820 1207959552 33 ⟨155,14348907⟩ ⟨1376,129140163⟩ (by decide +kernel) x p6
  have p8 := apply_gate i H 24 2359296 24 ⟨1376,129140163⟩ ⟨1367,129140163⟩ (by decide +kernel) x p7
  have p9 := apply_gate i H 2130 201326592 32 ⟨1367,129140163⟩ ⟨2,177147⟩ (by decide +kernel) x p8
  have p10 := apply_gate i H 3 2097152 27 ⟨2,177147⟩ ⟨2180,1162261467⟩ (by decide +kernel) x p9
  have p11 := apply_gate i H 4020 2147483648 37 ⟨2180,1162261467⟩ ⟨728,387420489⟩ (by decide +kernel) x p10
  have p12 := apply_gate i H 2004 1073741824 36 ⟨728,387420489⟩ ⟨1,531441⟩ (by decide +kernel) x p11
  have p13 := apply_gate i H 20 50331648 30 ⟨1,531441⟩ ⟨2,4782969⟩ (by decide +kernel) x p12
  exact p13

theorem at_levels (i : Inv P) (H : Law P) (lo : 9≤j) (p : P (1+3^j*x)) :
    ∀ k, j+5≤k → P (2+3^k*x) ∧ P (1+3^k*x) := by
  obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le lo
  intro k bound
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le bound
  induction s with
  | zero =>
    have e : 9+u+5+0=14+u := by omega
    rw [e,pow_add,Nat.mul_assoc]
    rw [pow_add,Nat.mul_assoc] at p
    have m:=entry i H (3^u*x) p
    exact ⟨m,turn i H _ m⟩
  | succ s ih =>
    have a : 9+u+5+s=13+(1+(u+s)) := by omega
    have b : 9+u+5+s.succ=14+(1+(u+s)) := by omega
    have q:=(ih (by omega)).2
    rw [a,pow_add 3 13,Nat.mul_assoc] at q
    rw [b,pow_add 3 14,Nat.mul_assoc]
    have m:=rise i H (3^(1+(u+s))*x) q
    exact ⟨m,turn i H _ m⟩

def Hits (x m : ℕ) : Prop := ∃ k : ℕ, (2^k*x)%m=2095%m

def Raise (m e : ℕ) : Prop :=
  ∀ j ∈ ([0,1,2] : List ℕ), ∃ r ∈ ([0,1,2] : List ℕ),
    (2^(e*r)*(2095%m+m*j))%(3*m)=2095%(3*m)
instance (m e : ℕ) : Decidable (Raise m e) := by unfold Raise;infer_instance

theorem raise_mod (m e : ℕ) (pos : 0 < m) (h : Raise m e) (old : Hits x m) :
    Hits x (3*m) := by
  obtain ⟨k,cut⟩:=old
  let u:=2^k*x%(3*m)
  have sm : u<3*m:=Nat.mod_lt _ (by omega)
  have rem : u%m=2095%m := by
    unfold u
    rw [Nat.mod_mod_of_dvd _ (by exact dvd_mul_left m 3)]
    exact cut
  have cap : u/m<3 := (Nat.div_lt_iff_lt_mul pos).mpr sm
  have dec : u=2095%m+m*(u/m) := by rw [←rem,Nat.mod_add_div]
  have cases3 (u' : ℕ) (sm' : u'<3) : u' ∈ ([0,1,2] : List ℕ) := by
    rcases (show u'=0 ∨ u'=1 ∨ u'=2 by omega) with rfl|rfl|rfl <;> decide
  obtain ⟨r,_,a⟩:=h (u/m) (cases3 _ cap)
  refine ⟨e*r+k,?_⟩
  rw [pow_add,Nat.mul_assoc]
  have v : 2^k*x ≡ u [MOD 3*m] := by
    show 2^k*x%(3*m)=u%(3*m)
    rw [Nat.mod_eq_of_lt sm]
  apply (v.mul_left (2^(e*r))).trans
  rw [←dec] at a
  exact a

theorem hits (unit : x%3≠0) : Hits x 2187 := by
  have h : Hits x 3 := by
    rcases (show x%3=1 ∨ x%3=2 by omega) with r|r
    · exact ⟨0,by simp;omega⟩
    exact ⟨1,by simp;omega⟩
  have a1 := raise_mod 3 2 (by decide) (by decide +kernel) h
  have a2 := raise_mod 9 6 (by decide) (by decide +kernel) a1
  have a3 := raise_mod 27 18 (by decide) (by decide +kernel) a2
  have a4 := raise_mod 81 54 (by decide) (by decide +kernel) a3
  have a5 := raise_mod 243 162 (by decide) (by decide +kernel) a4
  have a6 := raise_mod 729 486 (by decide) (by decide +kernel) a5
  exact a6

theorem unit_pow (u : x%3≠0) (k : ℕ) : 2^k*x%3≠0 := by
  induction k with
  | zero => simpa using u
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc]
    omega

theorem twice (i : Inv P) (x : ℕ) : P (2*x) ↔ P x := by
  simpa only [value,Nat.zero_add,Nat.one_mul] using
    (contact (x:=⟨0,2⟩) (y:=⟨0,1⟩) (i:=1) (j:=0) i (by decide +kernel) x)

theorem double_pow (i : Inv P) (k x : ℕ) : P (2^k*x) ↔ P x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc]
    exact (twice i _).trans ih

theorem two_rounds (i : Inv P) (x : ℕ) : P (1+4*x) ↔ P (1+3*x) :=
  contact (x:=⟨1,4⟩) (y:=⟨1,3⟩) (i:=2) (j:=0) i (by decide +kernel) x

theorem pair_pow (i : Inv P) (k x : ℕ) :
    P (1+2^(2*k)*x) ↔ P (1+3^k*x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2+2*k by omega,pow_add,pow_succ' (3:ℕ),
      Nat.mul_assoc (2^2),Nat.mul_assoc (3:ℕ)]
    apply (two_rounds i _).trans
    rw [show 3*(2^(2*k)*x)=2^(2*k)*(3*x) by exact Nat.mul_left_comm ..,
        show 3*(3^k*x)=3^k*(3*x) by exact Nat.mul_left_comm ..]
    exact ih (3*x)

theorem enough (i : Inv P) (H : Law P) (lo : 9≤j) (p : P (1+3^j*x)) (q : 2*(j+5)≤k) :
    P (1+2^k*x) := by
  have h := at_levels i H lo p
  let r:=k/2
  have big : j+5≤r := by unfold r;omega
  have diff : k=2*r ∨ k=2*r+1 := by unfold r;omega
  rcases diff with e|e
  · rw [e]
    exact (pair_pow i r x).mpr (h _ big).2
  rw [e,pow_succ,Nat.mul_assoc]
  apply (pair_pow i r (2*x)).mpr
  rw [Nat.mul_left_comm (3^r) 2]
  have a : P (1+2*(3^r*x)) ↔ P (2+3*(3^r*x)) :=
    contact (x:=⟨1,2⟩) (y:=⟨2,3⟩) (i:=1) (j:=0) i (by decide +kernel) (3^r*x)
  apply a.mpr
  have v := (h (r+1) (by omega)).1
  rw [pow_succ',Nat.mul_assoc] at v
  exact v

/-- On the forward nine-ray premise, a positive high level pays its cofactor. -/
theorem forward (i : Inv P) (H : Law P) (unit : x%3≠0) (lo : 9≤j)
    (p : P (1+3^j*x)) : P x := by
  let l:=2*(j+5)
  obtain ⟨k,a⟩:=hits (unit_pow unit l)
  have q : (2^(k+l)*x)%2187=2095 := by
    rw [pow_add,Nat.mul_assoc]
    exact a
  have big : 2*(j+5)≤k+l:=by unfold l;omega
  have b:=enough i H lo p big
  let u:=2^(k+l)*x/2187
  have v : 2^(k+l)*x=2095+2187*u := by unfold u;omega
  apply (double_pow i (k+l) x).mp
  rw [v] at b ⊢
  apply low i H u
  rwa [show 2096+2187*u=1+(2095+2187*u) by omega]

theorem odd_change (i : Inv P) (h : x%2=1) : P x ↔ P (1+3*x) := by
  obtain ⟨k,rfl⟩ : ∃ k, x=1+2*k := ⟨x/2,by omega⟩
  rw [show 1+3*(1+2*k)=4+6*k by omega]
  exact contact (x:=⟨1,2⟩) (y:=⟨4,6⟩) (i:=1) (j:=1) i (by decide +kernel) k

theorem pow_mod_three (j : ℕ) : (3^j)%2=1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    omega

theorem power (i : Inv P) (H : Law P) (unit : x%3≠0) (lo : 8≤j)
    (p : P (3^j*x)) : P x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases ev : x%2=0
    · have e : 3^j*x=2*(3^j*(x/2)) := by
        rw [Nat.mul_left_comm 2 (3^j),show 2*(x/2)=x by omega]
      rw [e] at p
      have y : P (x/2) := ih (x/2) (by omega) (by omega) ((twice i _).mp p)
      have done := (twice i (x/2)).mpr y
      rwa [show 2*(x/2)=x by omega] at done
    have odd : (3^j*x)%2=1 := by
      rw [Nat.mul_mod,pow_mod_three j,show x%2=1 by omega]
    have yes:=(odd_change i odd).mp p
    apply forward (j:=j+1) i H unit (by omega)
    rw [pow_succ',Nat.mul_assoc]
    exact yes

theorem both (i : Inv P) (H : Full P) :
    Law P ∧ Law (fun x => ¬P x) := by
  exact ⟨fun t hit => (H t hit).mp,fun t hit no good => no ((H t hit).mpr good)⟩

theorem plus_iff (i : Inv P) (H : Full P) (unit : x%3≠0) (lo : 9≤j) :
    P (1+3^j*x) ↔ P x := by
  refine ⟨forward i (both i H).1 unit lo,fun h => ?_⟩
  by_contra no
  exact (forward (P:=fun y => ¬P y) (fun y => (i y).not) (both i H).2 unit lo no) h

theorem power_iff (i : Inv P) (H : Full P) (unit : x%3≠0) (lo : 8≤j) :
    P (3^j*x) ↔ P x := by
  refine ⟨power i (both i H).1 unit lo,fun h => ?_⟩
  by_contra no
  exact (power (P:=fun y => ¬P y) (fun y => (i y).not) (both i H).2 unit lo no) h

theorem merge {r v h : ℕ} {f : Form} (i : Inv P) (H : Full P) (z : ℕ)
    (a : f.constant%3≠0) (b : f.slope%3=0)
    (c : Contact (buy r v) f h 0)
    (d : Contact (upper (buy r v)) ⟨1+19683*f.constant,19683*f.slope⟩ h 0) :
    Q P (B (r+v*z)) := by
  have l:=contact i c z
  have u:=contact i d z
  rw [upper_value _ _ (by simp [buy])] at u
  have eq : value (buy r v) z=B (r+v*z) := by
    simp only [value,buy,B,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [eq] at l u
  have p : value f z%3≠0 := by
    unfold value
    rw [Nat.add_mod,Nat.mul_mod,b]
    simpa using a
  have k : value ⟨1+19683*f.constant,19683*f.slope⟩ z=1+3^9*value f z := by
    simp only [show (3:ℕ)^9=19683 by decide,value,Nat.mul_add,Nat.add_assoc,Nat.mul_assoc]
  rw [k] at u
  exact l.trans (((plus_iff i H p (le_refl 9)).symm).trans u.symm)

theorem reverse_merge {r v h : ℕ} {f : Form} (i : Inv P) (H : Full P) (z : ℕ)
    (a : f.constant%3≠0) (b : f.slope%3=0)
    (c : Contact (upper (buy r v)) f h 0)
    (d : Contact (buy r v) ⟨1+19683*f.constant,19683*f.slope⟩ h 0) :
    Q P (B (r+v*z)) := by
  have l:=contact i c z
  have u:=contact i d z
  rw [upper_value _ _ (by simp [buy])] at l
  have eq : value (buy r v) z=B (r+v*z) := by
    simp only [value,buy,B,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [eq] at l u
  have p : value f z%3≠0 := by
    unfold value
    rw [Nat.add_mod,Nat.mul_mod,b]
    simpa using a
  have k : value ⟨1+19683*f.constant,19683*f.slope⟩ z=1+3^9*value f z := by
    simp only [show (3:ℕ)^9=19683 by decide,value,Nat.mul_add,Nat.add_assoc,Nat.mul_assoc]
  rw [k] at u
  exact u.trans ((plus_iff i H p (le_refl 9)).trans l.symm)

theorem left (i : Inv P) (H : Full P) (z : ℕ) :
    Q P (B (749407506+2147483648*z)) :=
  merge (h:=37) (f:=⟨61819,177147⟩) i H z (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem right (i : Inv P) (H : Full P) (z : ℕ) :
    Q P (B (5651218+16777216*z)) :=
  reverse_merge (h:=30) (f:=⟨2210,6561⟩) i H z (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem different (h : Service t) : t%1024≠274 ∧ t%1024≠786 ∧ t%1024≠256 := by
  obtain ⟨a,m,e⟩:=h
  simp only [points,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [] at e <;> omega

#print axioms apply_gate
#print axioms low
#print axioms rise
#print axioms turn
#print axioms entry
#print axioms at_levels
#print axioms raise_mod
#print axioms hits
#print axioms unit_pow
#print axioms twice
#print axioms double_pow
#print axioms two_rounds
#print axioms pair_pow
#print axioms enough
#print axioms forward
#print axioms odd_change
#print axioms pow_mod_three
#print axioms power
#print axioms both
#print axioms plus_iff
#print axioms power_iff
#print axioms merge
#print axioms reverse_merge
#print axioms left
#print axioms right
#print axioms different
end CollatzConjecture.Row314RelayPositive
