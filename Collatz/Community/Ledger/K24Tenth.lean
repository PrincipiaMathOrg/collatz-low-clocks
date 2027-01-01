import Collatz.Community.Ledger.K24Offset
import Collatz.Community.Ledger.K24Boundary

/-! One new gate instantiation suffices for both depth-34 cuts.
The same three directed steps work on a common parent of depth 31. -/
namespace CollatzConjecture.K24Tenth
open K24Tickets K24Arm K24Roundtrip
open K24Barrier (Allowed asForm r0 r1)
open NativeUpperPathAPI (Form Q value upper)
open Row314TwoFamilyIndependentFootprints (Shield)
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 80000
set_option Elab.async false

def leftRow := K24Offset.row (table.get ⟨297,by rw [table_length];decide⟩) 803
def rightRow := K24Offset.row (table.get ⟨349,by rw [table_length];decide⟩) 212

theorem parent {z k : ℕ} (hz : z<table.length)
    (h : k∈bits 845 table[z].2.2.2 0) : K24Offset.row table[z] k ∈ raw := by
  rw [rows]
  exact List.mem_flatMap.mpr ⟨_,List.getElem_mem hz,List.mem_map.mpr ⟨_,h,rfl⟩⟩

theorem present : leftRow ∈ raw ∧ rightRow ∈ raw :=
  ⟨parent (by rw [table_length]; decide : 297<table.length) (k:=803) (by decide +kernel),
   parent (by rw [table_length]; decide : 349<table.length) (k:=212) (by decide +kernel)⟩

def G := (table.get ⟨350,by rw [table_length];decide⟩)
def g := G.1.val
def n : ℕ := 2420890329
def x : Form := ⟨5848675195249177138,6232805962420322304,45⟩

theorem parameters :
    G.2.1="b124416_37554" ∧ G.2.2.1=0 ∧
    g.x=729231922 ∧ g.m=2415919104 ∧ g.p=28 ∧ g.q=2 ∧
    g.x+g.m*n=x.a ∧ g.m*2^17*3^9=x.s ∧ g.p+17=x.e ∧ g.q+9=11 ∧
    n=(A*x.s-M*g.x)/(M*g.m)+1 ∧ M*g.x≤A*x.s ∧
    x.a<cap*A ∧ x.s≤cap*M ∧ x.e<48 := by decide +kernel

theorem licensed : ∃ w : Code, w.g=g ∧ w.form=x ∧ w.P=45 ∧ w.Q=11 := by
  obtain ⟨_,_,_,_,_,_,a,s,p,q,_,_,pa,ps,_⟩ := parameters
  have mem : g∈gates := G.1.property
  obtain ⟨w,wg,wa,ws,wp,wq⟩ := K24Tickets.encode mem n 17 9
    (lt_of_eq_of_lt a pa) (le_trans s.le ps)
  refine ⟨w,wg,?_,wp.trans p,wq.trans q⟩
  rw [Code.form,wa.trans a,ws.trans s,wp.trans p]

def extra := licensed.choose
theorem extra_spec : extra.g=g ∧ extra.form=x ∧ extra.P=45 ∧ extra.Q=11 ∧ TicketOK extra :=
  ⟨licensed.choose_spec.1,licensed.choose_spec.2.1,licensed.choose_spec.2.2.1,
    licensed.choose_spec.2.2.2,ticket extra⟩

def tiny : List Form := [asForm leftRow,asForm rightRow,x]
def port := tiny.toArray
def path : List ℕ := [2,1,4]
def p : ℕ := 1298851840

theorem check31 : NativeUpperPathAPI.check port p 31 (upper buyer) buyer path=true :=
  by decide +kernel
theorem check34 :
    NativeUpperPathAPI.check port r0 34 (upper buyer) buyer path=true ∧
    NativeUpperPathAPI.check port r1 34 (upper buyer) buyer path=true :=
  by decide +kernel

theorem path_boundary :
    NativeUpperPathAPI.check port (p%2^30) 30 (upper buyer) buyer path=false ∧
    r0%2^31=p ∧ r1%2^31=p ∧ 12036270080%2^31=p := by decide +kernel

theorem members {f : Form} (hf : f∈tiny) :
    f=asForm leftRow ∨ f=asForm rightRow ∨ f=x := by simpa [tiny] using hf

theorem outside_box : ¬Allowed x := by
  intro hx
  have h : ∀ i : Fin port.size, Allowed port[i] := by
    intro i
    have hi : port[i.val] ∈ tiny := by
      simpa only [port,List.mem_toArray] using Array.getElem_mem (xs:=port) i.isLt
    change Allowed port[i.val]
    rcases members hi with a|b|c
    · rw [a];exact K24Barrier.original _ present.1
    · rw [b];exact K24Barrier.original _ present.2
    · rwa [c]
  have no := (K24Barrier.impossible h path).1
  rw [check34.1] at no
  contradiction

theorem original {r : Raw} (hr : r∈raw) : ∃ w : Code, w.form=asForm r := by
  obtain ⟨w,_,a,s,p',_⟩:=coded ⟨r,hr⟩
  refine ⟨w,?_⟩
  rw [Code.form,a,s,p']
  rfl

theorem funded {old : ℕ → ℕ} {K : ℕ} (pk : 0<K)
    (fee : Fee old K) (p1 : P1 old K) {P : ℕ → Prop} {u : ℕ}
    (sh : Shield (B u)) (below : Row314CommonRank.Below old P (B u)) :
    NativeUpperPathAPI.Wallet port P u := by
  intro i
  change 0 < port[i.val].a ∧ Q P (value port[i.val] u)
  have hi : port[i.val] ∈ tiny := by
    simpa only [port,List.mem_toArray] using Array.getElem_mem (xs:=port) i.isLt
  have valid : ∃ w : Code, w.form=port[i.val] := by
    rcases members hi with a|b|c
    · rw [a];exact original present.1
    · rw [b];exact original present.2
    · exact ⟨extra,extra_spec.2.1.trans c.symm⟩
  obtain ⟨w,eq⟩:=valid
  rw [←eq]
  exact ⟨(ticket w).1,affordable pk gates_valid fee p1 [w] sh below w (by simp)⟩

theorem whole {old : ℕ → ℕ} {K : ℕ} (pk : 0<K)
    (fee : Fee old K) (p1 : P1 old K) {P : ℕ → Prop} (inv : Inv P) {u : ℕ}
    (addr : u%2^31=p) (sh : Shield (B u))
    (below : Row314CommonRank.Below old P (B u)) : Q P (B u) := by
  have e : p+2^31*(u/2^31)=u := by rw [←addr,Nat.mod_add_div]
  have bud : NativeUpperPathAPI.Wallet port P (p+2^31*(u/2^31)) := by
    rw [e]
    exact funded pk fee p1 sh below
  have v := NativeUpperPathAPI.chain inv check31 _ bud
  rw [e,NativeUpperPathAPI.upper_value (by decide : 0<buyer.a)] at v
  exact v

def targets := r0::r1::K24Offset.paths.map Prod.fst
theorem nineteen : targets.length=19 ∧ targets.Nodup ∧
    ∀ r∈targets, r<2^34 ∧ r%4096=2048 := by decide +kernel

theorem classify {u : ℕ} (addr : u%2^34 ∈ targets) :
    u%2^31=p ∨ u%2^34 ∈ K24Offset.paths.map Prod.fst := by
  simp only [targets,List.mem_cons] at addr
  rcases addr with a|b|c
  · left
    rw [←Nat.mod_mod_of_dvd u (by decide : 2^31 ∣ 2^34),a]
    exact path_boundary.2.1
  · left
    rw [←Nat.mod_mod_of_dvd u (by decide : 2^31 ∣ 2^34),b]
    exact path_boundary.2.2.1
  · exact Or.inr c

theorem aggregate {old : ℕ → ℕ} {K : ℕ} (pk : 0<K)
    (fee : Fee old K) (p1 : P1 old K) {P : ℕ → Prop} (inv : Inv P) {u : ℕ}
    (addr : u%2^34 ∈ targets) (sh : Shield (B u))
    (below : Row314CommonRank.Below old P (B u)) : Q P (B u) := by
  rcases classify addr with h|h
  · exact whole pk fee p1 inv h sh below
  · exact K24Offset.repaired pk fee p1 inv h sh below


/-- The new helper uses between 1/32768 and 1/32767 of the
strict intercept/slope budget, for every buyer on this ray. -/
theorem margin (u : ℕ) :
    value x u = 32768*B u + 65942066 ∧
    32767*value x u < cap*B u ∧ cap*B u < 32768*value x u := by
  unfold value x cap B A M
  dsimp
  omega

def miss (f : Form) := !decide (NativeUpperPathAPI.Match (p%2^30) 30 f (upper buyer))
theorem isolated :
    miss buyer=true ∧ tiny.all (fun f => miss f && miss (upper f))=true := by decide +kernel

/-- At the parent no endpoint in this specific three-helper wallet
matches the target. This excludes every word on that wallet. -/
theorem no_parent (w : List ℕ) :
    NativeUpperPathAPI.check port (p%2^30) 30 (upper buyer) buyer w=false := by
  suffices ∀ f : Form, miss f=true →
      NativeUpperPathAPI.check port (p%2^30) 30 (upper buyer) f w=false from
    this buyer isolated.1
  induction w with
  | nil =>
    intro f h
    simpa only [NativeUpperPathAPI.check,miss,Bool.not_eq_true'] using h
  | cons i rest ih =>
    intro f _
    by_cases h : i/2<port.size
    · have m : port[i/2] ∈ tiny := by
        simpa only [port,List.mem_toArray] using Array.getElem_mem (xs:=port) h
      have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp isolated.2 _ m)
      have live (b : Bool) : miss (NativeUpperPathAPI.side b port[i/2])=true := by
        cases b
        · exact both.1
        · exact both.2
      simp only [NativeUpperPathAPI.check,dite_eq_left h,ih _ (live _),Bool.and_false]
    · simp [NativeUpperPathAPI.check,h]

open Row314CriticalOriginal (old)
open Row314CostedPointed (K)

theorem whole_old {P : ℕ → Prop} (inv : Inv P) {u : ℕ}
    (addr : u%2^31=p) (sh : Shield (B u))
    (below : Row314CommonRank.Below old P (B u)) : Q P (B u) :=
  whole (Nat.succ_pos _) old_fee old_shield inv addr sh below

theorem all_old {P : ℕ → Prop} (inv : Inv P) {u : ℕ}
    (addr : u%2^34 ∈ targets) (sh : Shield (B u))
    (below : Row314CommonRank.Below old P (B u)) : Q P (B u) := by
  rcases classify addr with h|h
  · exact whole_old inv h sh below
  · exact K24Offset.repaired_old inv h sh below

#print axioms whole_old
#print axioms all_old
#print axioms no_parent
#print axioms aggregate
#print axioms outside_box
end
end CollatzConjecture.K24Tenth
