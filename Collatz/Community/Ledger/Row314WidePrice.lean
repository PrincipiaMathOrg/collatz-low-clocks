import Collatz.Community.Ledger.Row314UnitContacts
import Collatz.Community.Ledger.Row314WideRank
import Collatz.Community.Ledger.Row314PartialRequests

namespace CollatzConjecture.Row314WidePrice
open Row314UnitContacts (Near Room near price29 near29 near40)
open Row314CriticalOriginal (old L lp two_original original_buyer original_distinct)
open Row314CriticalTransfer (Active Link Distinct Valid Inv)
open Row314CommonRank (Below parent)
open Row314Ray40Price (buyer)
open Row314Ray29Transfer (B)
open Row314FilteredPairs (Filtered)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)

set_option maxRecDepth 90000
set_option maxHeartbeats 98000000
set_option exponentiation.threshold 8192


abbrev h29 (t : ℕ) := 65971437328+39182082048*t
abbrev h40 (t : ℕ) := 44533800478+34828517376*t
abbrev x29 (t : ℕ) := 652305473+387420489*t
abbrev y29 (t : ℕ) := 1956916415+1162261467*t
abbrev x40 (t : ℕ) := 1981514927+1549681956*t

def Offer (c : ℕ) :=
  Row314WideRank.Offer c ∨ (∃ t, c=h29 t) ∨ ∃ t, c=h40 t

theorem eligible {d : ℕ} (h : Offer d) : Valid d ∧ d%72≠10 := by
  rcases h with w|⟨t,rfl⟩|⟨t,rfl⟩
  · exact Row314WideRank.eligible w
  · unfold Valid h29; omega
  unfold Valid h40; omega

theorem request {z : ℕ} {P : ℕ → Prop} (inv : Inv P)
    (p : 0 < z) (u : z%3≠0) (miss : ¬(P z ↔ P 1)) :
    ∃ d, Offer d ∧ d < 22*z ∧ ¬Q P d := by
  obtain ⟨d,o,lt,q⟩ := Row314WideRank.request inv p u miss
  exact ⟨d,.inl o,lt,q⟩

private theorem run (a d j l s : ℕ) (dv : 2^j ∣ d)
    (check : shortcutStep^[j] a=l ∧ shortcutSlope j a*(d/2^j)=s) (t : ℕ) :
    shortcutStep^[j] (a+d*t)=l+s*t := by
  rw [ForwardSourceReduction.iterate_on_ray dv,check.1,check.2]

private theorem high (a d j l s : ℕ) (pos : 0 < a) (dv : 2^j ∣ 9*d)
    (check : shortcutStep^[j] (9*a-1)=l ∧ shortcutSlope j (9*a-1)*(9*d/2^j)=s) (t : ℕ) :
    shortcutStep^[j] (9*(a+d*t)-1)=l+s*t := by
  rw [show 9*(a+d*t)-1=9*a-1+(9*d)*t by rw [Nat.mul_add,← Nat.mul_assoc]; omega]
  exact run _ _ j _ _ dv check t

/-- The switch retains all previous sparse prices when true. -/
noncomputable def base (keep : Bool) (c : ℕ) : ℕ :=
  if keep then Row314CommonSparse.cost c else 1729*old c

noncomputable def cost (keep : Bool) (M c : ℕ) : ℕ := by
  classical
  exact if Offer c then min (2*base keep c) (2*(1729*(M*c))+1) else 2*base keep c

def Paid (keep : Bool) (M c : ℕ) :=
  ∀ P, Row314CriticalTransfer.Inv P → Below (cost keep M) P c → Q P c

variable {keep : Bool} {M d c b g z : ℕ} {P : ℕ → Prop}

theorem first_cap (d : ℕ) : cost keep M d ≤ 2*base keep d := by
  unfold cost
  split
  · exact min_le_left _ _
  exact le_rfl

theorem ceiling (d : ℕ) : cost keep M d ≤ 2*(1729*old d) := by
  apply (first_cap d).trans
  unfold base
  split
  · exact Nat.mul_le_mul_left _ (Row314CommonSparse.ceiling d)
  exact le_rfl

theorem discount (o : Offer d) : cost keep M d ≤ 2*(1729*(M*d))+1 := by
  unfold cost
  rw [if_pos o]
  exact min_le_right _ _

theorem protected_price (s : b%72=10) : cost keep M b=2*base keep b := by
  unfold cost
  exact if_neg (fun h => (eligible h).2 s)

theorem fixed (s : b%144=82) : cost keep M b=2*(1729*old b) := by
  rw [protected_price (by omega : b%72=10)]
  unfold base
  split
  · rw [Row314CommonSparse.protected_at (b:=b) (by omega)]
  rfl

theorem earlier (eq : cost keep M b=2*(1729*old b)) (low : Below (cost keep M) P b) :
    Below old P b := by
  intro c p u l
  exact low _ p u ((ceiling c).trans_lt (by omega))

theorem previous (eq : cost true M b=2*Row314CommonSparse.cost b)
    (low : Below (cost true M) P b) : Below Row314CommonSparse.cost P b := by
  intro c p u l
  have h : cost true M c ≤ 2*Row314CommonSparse.cost c := first_cap c
  exact low _ p u (by omega)

theorem common_replay (s : b%72=10) (known : Row314CommonSparse.Paid b) :
    Paid true M b := by
  intro P inv low
  exact known P inv (previous (protected_price (keep:=true) s) low)

theorem replay (h : ℕ) (inv : Inv P)
    (known : Below Row314ResidualBuyerRank.rank P (parent h) → Q P (parent h))
    (low : Below (cost keep M) P (parent h)) : Q P (parent h) :=
  (Row314CriticalHead.step inv (parent h)).mpr known
    (earlier (fixed (b:=parent h) (by unfold parent; omega)) low)

theorem interval (mp : 0 < M) (inv : Inv P) (low : Below (cost keep M) P b)
    (p : 0 < z) (u : z%3≠0) (room : 2*(1729*(M*(22*z))) ≤ cost keep M b) :
    P z ↔ P 1 := by
  by_contra miss
  obtain ⟨d,o,lt,bad⟩ := request inv p u miss
  have v := (eligible o).1
  have l := Nat.mul_lt_mul_of_pos_left lt mp
  exact bad (low _ v.1 v.2 ((discount o).trans_lt (by omega)))

theorem purchase {T : ℕ} (mp : 0 < M) (s : b%144=82) (w : Near b g)
    (fee : T*b ≤ old b) (room : M*22 ≤ T*g) : Paid keep M b := by
  obtain ⟨x,y,h,k,eq⟩ := w
  intro P inv low
  have cash (z : ℕ) (r : Room b g z) : P z ↔ P 1 := by
    obtain ⟨p,u,lt⟩ := r
    apply interval mp inv low p u
    rw [fixed s]
    have h1 := Nat.mul_le_mul_right z room
    rw [mul_assoc M, mul_assoc T] at h1
    have h2 := Nat.mul_le_mul_left T lt.le
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h1.trans (h2.trans fee)))
  exact (eq P inv (earlier (fixed s) low)).mpr ((cash x h).trans (cash y k).symm)

open OneFamilyChainEndToEnd (label_iterate)

def Pass (b g : ℕ) : Prop :=
  ∀ P, Row314CriticalTransfer.Inv P → Below old P b →
    (∀ d, Offer d → g*d < b → Q P d) → Q P b

theorem cash (inv : Inv P) (pay : ∀ d, Offer d → g*d < b → Q P d)
    (p : 0 < z) (u : z%3≠0) (gt : g*(22*z) < b) : P z ↔ P 1 := by
  by_contra no
  obtain ⟨d,o,l,bad⟩ := request inv p u no
  exact bad (pay d o ((Nat.mul_le_mul_left _ l.le).trans_lt gt))

theorem of_near (w : Near b g) {k : ℕ} (margin : k*22 ≤ g) : Pass b k := by
  obtain ⟨x,y,q,r,h⟩ := w
  intro P inv low pay
  have room (z : ℕ) (e : Room b g z) : P z ↔ P 1 := by
    apply cash inv pay e.1 e.2.1
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right _ margin).trans_lt e.2.2
  exact (h P inv low).mpr ((room x q).trans (room y r).symm)

theorem relay29 (inv : Inv P) (t : ℕ) :
    (P (B t) ↔ P (9*h29 t-1)) ∧ (P (h29 t) ↔ P (x29 t)) ∧
      (P (9*B t-1) ↔ P (y29 t)) := by
  have u := label_iterate inv 24 (B t)
  have v := label_iterate inv 13 (9*h29 t-1)
  have r := label_iterate inv 13 (h29 t)
  have s := label_iterate inv 24 (9*B t-1)
  unfold B at u s
  unfold h29 at v r
  rw [run 5004055690642 2972033482752 24 1426592066453 847288609443
    (by decide +kernel) (by decide +kernel) t] at u
  rw [high 65971437328 39182082048 13 1426592066453 847288609443
    (by decide) (by decide +kernel) (by decide +kernel) t] at v
  rw [run 65971437328 39182082048 13 652305473 387420489
    (by decide +kernel) (by decide +kernel) t] at r
  rw [high 5004055690642 2972033482752 24 1956916415 1162261467
    (by decide) (by decide +kernel) (by decide +kernel) t] at s
  exact ⟨u.trans v.symm,r,s⟩

theorem pass29 (t : ℕ) : Pass (B t) 75 := by
  intro P inv _ pay
  obtain ⟨l,r,h⟩ := relay29 inv t
  have cal : Q P (h29 t) := pay _ (.inr (.inl ⟨t,rfl⟩)) (by unfold h29 B; omega)
  have x : P (x29 t) ↔ P 1 :=
    cash (z:=x29 t) inv pay (by unfold x29; omega) (by unfold x29; omega) (by unfold x29 B; omega)
  have y : P (y29 t) ↔ P 1 :=
    cash (z:=y29 t) inv pay (by unfold y29; omega) (by unfold y29; omega) (by unfold y29 B; omega)
  exact ((l.trans cal.symm).trans (r.trans x)).trans (h.trans y).symm

open Row314Ray40Prior (A D J)
open Row314Ray40Contacts (X W)

theorem relay40 (inv : Inv P) (t : ℕ) :
    (P (9*h40 t-1) ↔ P (X t)) ∧ (P (h40 t) ↔ P (x40 t)) := by
  have l := label_iterate inv 16 (9*h40 t-1)
  have r := label_iterate inv 16 (h40 t)
  have y := label_iterate inv 2 (x40 t)
  unfold h40 at l r
  unfold x40 at y
  rw [high 44533800478 34828517376 16 40125677255 31381059609
    (by decide) (by decide +kernel) (by decide +kernel) t] at l
  rw [run 44533800478 34828517376 16 4458408587 3486784401
    (by decide +kernel) (by decide +kernel) t] at r
  rw [run 1981514927 1549681956 2 4458408587 3486784401
    (by decide +kernel) (by decide +kernel) t] at y
  exact ⟨l,r.trans y.symm⟩

theorem pass40 (t : ℕ) : Pass (buyer t) 606 := by
  intro P inv low pay
  apply (Row314Ray40Prior.equivalent inv low).mpr
  obtain ⟨a,b,_,j⟩ := Row314Ray40Prior.contacts inv t
  obtain ⟨l,r⟩ := relay40 inv t
  have cal : Q P (h40 t) := pay _ (.inr (.inr ⟨t,rfl⟩)) (by unfold h40 buyer; omega)
  have x : P (x40 t) ↔ P 1 :=
    cash (z:=x40 t) inv pay (by unfold x40; omega) (by unfold x40; omega) (by unfold x40 buyer; omega)
  have y : P (J t) ↔ P 1 :=
    cash (z:=J t) inv pay (by unfold J; omega) (by unfold J; omega) (by unfold J buyer; omega)
  exact (((a.trans l.symm).trans cal.symm).trans (r.trans x)).trans
    ((b.trans j.symm).trans y).symm

theorem buy {k : ℕ} (s : b%144=82) (w : Pass b g)
    (eq : old b=L*b) (le : k ≤ g) : Paid keep (L*k) b := by
  intro P inv low
  have f : cost keep (L*k) b=2*(1729*old b) := fixed s
  apply w P inv (earlier f low)
  intro d h lt
  have v := (eligible h).1
  have l := Nat.mul_lt_mul_of_pos_left ((Nat.mul_le_mul_right d le).trans_lt lt) lp
  apply low d v.1 v.2
  apply (discount h).trans_lt
  rw [mul_assoc L,f,eq]
  omega

theorem buy29 (keep : Bool) (t : ℕ) : Paid keep (L*75) (B t) :=
  buy (b:=B t) (by unfold B; omega) (pass29 t) (price29 t) le_rfl

theorem buy40 (keep : Bool) (t : ℕ) : Paid keep (L*75) (buyer t) :=
  buy (b:=buyer t) (by unfold buyer; omega) (pass40 t) (original_buyer t) (by decide)

theorem ordinary {k : ℕ} (kp : 0 < k) (s : b%144=82) (w : Near b g)
    (eq : old b=L*b) (gap : k*22 ≤ g) : Paid keep (L*k) b := by
  apply purchase (Nat.mul_pos lp kp) s w eq.symm.le
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ gap

def New (keep : Bool) (M d : ℕ) : Prop :=
  Offer d ∧ cost keep M d=2*(1729*(M*d))+1 ∧ cost keep M d < 2*base keep d

def Sparse (keep : Bool) (M d : ℕ) : Prop :=
  keep=true ∧ Row314CommonSparse.Moved d ∧ cost keep M d=2*(1917*(L*d))

def Prior (keep : Bool) (M d : ℕ) : Prop :=
  Active old d ∧ cost keep M d=2*(1729*old d)

theorem classify (a : Active (cost keep M) d) :
    Prior keep M d ∨ Sparse keep M d ∨ New keep M d := by
  obtain ⟨v,P,inv,low,bad⟩ := a
  rcases (first_cap (M:=M) (keep:=keep) d).eq_or_lt with e|e
  · cases keep with
    | false =>
      exact .inl ⟨⟨v,P,inv,earlier e low,bad⟩,e⟩
    | true =>
      have ca : Active Row314CommonSparse.cost d := ⟨v,P,inv,previous e low,bad⟩
      change cost true M d=2*Row314CommonSparse.cost d at e
      rcases Row314CommonSparse.classify ca with ⟨o,h⟩|m
      · rw [h] at e
        exact .inl ⟨o,e⟩
      rw [m.exact_cost] at e
      exact .inr (.inl ⟨rfl,m,e⟩)
  have o : Offer d := by
    by_contra no
    unfold cost at e
    rw [if_neg no] at e
    omega
  refine .inr (.inr ⟨o,?_,e⟩)
  unfold cost at e ⊢
  rw [if_pos o] at e ⊢
  omega

theorem even_case (a : Active (cost keep M) d) :
    (Active (base keep) d ∧ cost keep M d=2*base keep d) ∨ New keep M d := by
  rcases (first_cap (keep:=keep) (M:=M) d).eq_or_lt with eq|lt
  · obtain ⟨w,P,inv,low,bad⟩ := a
    refine .inl ⟨⟨w,P,inv,?_,bad⟩,eq⟩
    intro c p u l
    exact low _ p u ((first_cap c).trans_lt (by omega))
  have o : Offer d := by
    by_contra no
    unfold cost at lt
    rw [if_neg no] at lt
    omega
  refine .inr ⟨o,?_,lt⟩
  unfold cost at lt ⊢
  rw [if_pos o] at lt ⊢
  omega

theorem separate : Distinct (base keep) := by
  cases keep
  · intro b d a e eq
    have take {x} (h : Active (base false) x) : Active old x := by
      obtain ⟨v,P,inv,low,bad⟩ := h
      refine ⟨v,P,inv,?_,bad⟩
      intro c p u lt
      exact low _ p u (Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < (1729:ℕ)))
    change 1729*old b=1729*old d at eq
    exact original_distinct (take a) (take e) (by omega)
  exact Row314CommonSparse.distinct

theorem distinct (keep : Bool) (mp : 0 < M) : Distinct (cost keep M) := by
  intro b d a f eq
  rcases even_case a with ⟨x,xp⟩|⟨_,xp,_⟩ <;>
    rcases even_case f with ⟨y,yp⟩|⟨_,yp,_⟩
  · rw [xp,yp] at eq
    exact separate x y (by omega)
  · rw [xp,yp] at eq
    omega
  · rw [xp,yp] at eq
    omega
  rw [xp,yp] at eq
  exact Nat.eq_of_mul_eq_mul_left mp (by omega)

theorem forward (keep : Bool) (mp : 0 < M) (a : Active old b) :
    ∃! d, Link old b (cost keep M) d :=
  Row314CriticalTransfer.exists_link a (distinct keep mp)

theorem reverse (a : Active (cost keep M) d) :
    ∃! b, Link (cost keep M) d old b :=
  Row314CriticalTransfer.exists_link a original_distinct

theorem same (h : Active (cost keep M) d) (e : Prior keep M d) :
    Link (cost keep M) d old d := by
  obtain ⟨v,P,inv,low,miss⟩ := h
  exact ⟨v,v,⟨P,inv,low,earlier e.2 low,miss⟩,.inl ⟨fun _ _ _ _ => Iff.rfl,
    fun _ _ _ _ => Iff.rfl⟩⟩

theorem budget (l : Link (cost keep M) d old b) (m : New keep M d) :
    M*d < old b := by
  have h := l.first_cost.trans (ceiling b)
  rw [m.2.1] at h
  omega

theorem relative {k : ℕ} (l : Link (cost keep (L*k)) d old b)
    (m : New keep (L*k) d) : k*d < b := by
  have h := budget l m
  rw [mul_assoc L] at h
  have le : old b ≤ L*b := by
    obtain ⟨_,f|f⟩ := two_original l.flip.active
    · exact f.trans_le (Nat.le_mul_of_pos_left _ lp)
    exact f.le
  by_contra! no
  exact (not_le_of_gt (h.trans_le le)) (Nat.mul_le_mul_left _ no)

theorem sparse_bound (l : Link (cost keep M) d old b) (s : Sparse keep M d) :
    1917*d < 1729*b := by
  have h := l.first_cost.trans (ceiling b)
  rw [s.2.2] at h
  have ne := Row314CommonSparse.split_prices l.flip.active d
  have lt : 1917*(L*d) < 1729*old b := by omega
  have le : old b ≤ L*b := by
    obtain ⟨_,f|f⟩ := two_original l.flip.active
    · exact f.trans_le (Nat.le_mul_of_pos_left _ lp)
    exact f.le
  have e := lt.trans_le (Nat.mul_le_mul_left 1729 le)
  rw [mul_left_comm 1917 L,mul_left_comm 1729 L] at e
  by_contra! no
  exact (not_le_of_gt e) (Nat.mul_le_mul_left _ no)

theorem call (l : Link old b (cost keep M) d) (p : Pass b g) :
    ∃ e, Offer e ∧ g*e < b ∧ cost keep M d ≤ 2*(1729*(M*e))+1 := by
  obtain ⟨P,inv,low,q,bad⟩ := l.separated
  by_contra no
  apply bad
  apply p P inv low
  intro e o lt
  have v := (eligible o).1
  exact q e v.1 v.2 (lt_of_not_ge (fun le =>
    no ⟨e,o,lt,le.trans (discount o)⟩))

theorem new_limit (mp : 0 < M) (l : Link old b (cost keep M) d)
    (q : New keep M d) (p : Pass b g) : g*d < b := by
  obtain ⟨e,_,lt,h⟩ := call l p
  rw [q.2.1] at h
  have le : d ≤ e := by
    by_contra! no
    have := Nat.mul_lt_mul_of_pos_left no mp
    omega
  exact (Nat.mul_le_mul_left _ le).trans_lt lt

theorem sparse_limit {k : ℕ} (kp : 0 < k) (l : Link old b (cost keep (L*k)) d)
    (q : Sparse keep (L*k) d) (p : Pass b g) : 1917*(g*d) < 1729*(k*b) := by
  obtain ⟨e,_,lt,h⟩ := call l p
  rw [q.2.2] at h
  have h1 : 1917*(L*d) ≤ 1729*((L*k)*e) := by omega
  rw [mul_assoc L,mul_left_comm 1917 L,mul_left_comm 1729 L] at h1
  have lz : 1917*d ≤ 1729*(k*e) := by
    by_contra! no
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left no lp)) h1
  calc
    1917*(g*d) = g*(1917*d) := by ring
    _ ≤ g*(1729*(k*e)) := Nat.mul_le_mul_left _ lz
    _ = 1729*(k*(g*e)) := by ring
    _ < 1729*(k*b) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left lt kp) (by decide)

theorem changed {k : ℕ} (l : Link old b (cost keep (L*k)) d)
    (w : Pass b g) (price : old b=L*b) (le : k ≤ g) :
    Sparse keep (L*k) d ∨ New keep (L*k) d := by
  rcases classify l.flip.active with v|rest
  · have eq : d=b := (same l.flip.active v).unique l.flip original_distinct
    have row := (two_original l.active).1
    obtain ⟨_,P,inv,low,bad⟩ := l.flip.active
    rw [eq] at low bad
    exact (bad (buy (by omega) w price le P inv low)).elim
  exact rest

theorem shift (l : Link old b (cost keep (L*1)) d)
    (w : Pass b g) (price : old b=L*b) (ge : 1 ≤ g) :
    (Sparse keep (L*1) d ∨ New keep (L*1) d) ∧ g*d < b := by
  have m := changed l w price ge
  refine ⟨m,?_⟩
  rcases m with s|n
  · have := sparse_limit (by decide) l s w
    omega
  exact new_limit (Nat.mul_pos lp (by decide)) l n w

theorem paired29 (keep : Bool) {t : ℕ} (a : Active old (B t)) :
    ∃! d, Link old (B t) (cost keep (L*1)) d ∧ 75*d < B t := by
  obtain ⟨d,l,u⟩ := forward keep (Nat.mul_pos lp (by decide : 0 < (1:ℕ))) a
  exact ⟨d,⟨l,(shift l (pass29 t) (price29 t) (by decide)).2⟩,fun _ e => u _ e.1⟩

theorem paired40 (keep : Bool) {t : ℕ} (a : Active old (buyer t)) :
    ∃! d, Link old (buyer t) (cost keep (L*1)) d ∧ 606*d < buyer t := by
  obtain ⟨d,l,u⟩ := forward keep (Nat.mul_pos lp (by decide : 0 < (1:ℕ))) a
  exact ⟨d,⟨l,(shift l (pass40 t) (original_buyer t) (by decide)).2⟩,fun _ e => u _ e.1⟩

theorem both_tight {n : ℕ} (l : Link old (buyer n) (cost false (L*75)) d) :
    Offer d ∧ 606*d < buyer n := by
  rcases changed l (pass40 n) (original_buyer n) (by decide) with s|w
  · have f := s.1
    contradiction
  exact ⟨w.1,new_limit (Nat.mul_pos lp (by decide)) l w (pass40 n)⟩

def Guarded (b : ℕ) :=
  ∃ h j c n, b=parent h ∧ Filtered h j c n ∧ ¬Row314PartialRequests.Family (parent j)

theorem guarded (a : Active old b) : Guarded b := by
  obtain ⟨h,rfl,_⟩ := Row314CriticalHead.guards a
  obtain ⟨j,c,n,k,x⟩ := Row314RequestedHead.from_old a
  have f := Row314FilteredPairs.need (Row314PairedFrontier.keep k x) x
  exact ⟨h,j,c,n,rfl,f,Row314PartialAudit.outside f.kept.1.revised.2.1⟩

def Needed (keep : Bool) (k d : ℕ) : Prop :=
  (Guarded d ∧ (old d=L*d → ∀ g, Pass d g → g < k)) ∨
  (∃ b, Guarded b ∧ Link (cost keep (L*k)) d old b ∧
    ((Sparse keep (L*k) d ∧ 1917*d < 1729*b ∧
       ∀ g, Pass b g → 1917*(g*d) < 1729*(k*b)) ∨
     (New keep (L*k) d ∧ k*d < b ∧ ∀ g, Pass b g → g*d < b)))

theorem needed {k : ℕ} (kp : 0 < k) (a : Active (cost keep (L*k)) d) : Needed keep k d := by
  obtain ⟨b,l,_⟩ := reverse a
  rcases classify a with ⟨v,_⟩|s|n
  · refine .inl ⟨guarded v,?_⟩
    intro eq g w
    by_contra! ge
    have row := (two_original v).1
    obtain ⟨_,P,inv,low,bad⟩ := a
    exact bad (buy (by omega) w eq ge P inv low)
  · exact .inr ⟨b,guarded l.flip.active,l,.inl ⟨s,sparse_bound l s,
      fun _ h => sparse_limit kp l.flip s h⟩⟩
  exact .inr ⟨b,guarded l.flip.active,l,.inr ⟨n,relative l n,
    fun _ h => new_limit (Nat.mul_pos lp kp) l.flip n h⟩⟩

def Remaining (keep : Bool) (k : ℕ) (P : ℕ → Prop) :=
  ∀ d, Valid d → Needed keep k d → Below (cost keep (L*k)) P d → Q P d

theorem all {k : ℕ} (mp : 0 < k) (inv : Inv P) (solve : Remaining keep k P) :
    ∀ b, Valid b → Q P b := by
  have h (n : ℕ) : ∀ d, Valid d → cost keep (L*k) d=n → Q P d := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d v eq
      have low : Below (cost keep (L*k)) P d := fun c pos u lt => ih _ (lt.trans_eq eq) c ⟨pos,u⟩ rfl
      by_contra no
      exact no (solve d v (needed mp ⟨v,P,inv,low,no⟩) low)
  exact fun d v => h _ d v rfl

theorem open_steps_iff (keep : Bool) {k : ℕ} (mp : 0 < k) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining keep k ReachesOne := by
  constructor
  · intro done d v _ _
    have ok := collatz_of_open_steps done.1 done.2
    have pos := v.1
    exact iff_of_true (ok _ pos) (ok (9*d-1) (by omega))
  intro solve
  have gates := all mp reachesOne_shortcut_invariant solve
  apply Row314FilteredPairs.open_steps_iff.mpr
  intro h _ _
  exact gates (parent h) ⟨by unfold parent; omega,by unfold parent; omega⟩

#print axioms common_replay
#print axioms replay
#print axioms interval
#print axioms purchase
#print axioms relay29
#print axioms pass29
#print axioms relay40
#print axioms pass40
#print axioms buy
#print axioms buy29
#print axioms buy40
#print axioms ordinary
#print axioms classify
#print axioms distinct
#print axioms forward
#print axioms reverse
#print axioms relative
#print axioms new_limit
#print axioms sparse_limit
#print axioms shift
#print axioms paired29
#print axioms paired40
#print axioms both_tight
#print axioms needed
#print axioms open_steps_iff
end CollatzConjecture.Row314WidePrice
