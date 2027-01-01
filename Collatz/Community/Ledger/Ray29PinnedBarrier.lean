import Collatz.Community.Ledger.Ray29Pinned
import Collatz.Community.Ledger.Ray29PivotScreen

/-! A proof of the remaining lower part of the prefix classification:
no synchronous path at any depth for the first 170 helpers. -/
namespace CollatzConjecture.Ray29PinnedBarrier
open NativeUpperPathAPI Ray29SecondPool Ray29SecondFast Ray29Pinned RaySynchronousPivot
noncomputable section
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000
set_option Elab.async false

def valid (g : Form) : Prop := 2^g.e*(g.s/2^g.e) = g.s
instance (g : Form) : Decidable (valid g) := by unfold valid;infer_instance
def initial (g : Form) : Port := (g.a,(g.s/2^g.e : ℕ))
def label (r h : ℕ) (g : Form) : Port :=
  ((shortcutStep^[g.e+h] (value g r):ℕ), (shortcutSlope (g.e+h) (value g r)*(g.s/2^g.e):ℕ))

theorem integer_iterate (d a z : ℕ) :
    (step 1)^[d] (a,z) =
      ((shortcutStep^[d] a : ℤ), ((shortcutSlope d a*z:ℕ):ℤ)) := by
  induction d generalizing a z with
  | zero =>
    change ((a:ℤ),(z:ℤ)) = ((a:ℤ),((1*z:ℕ):ℤ))
    simp
  | succ d ih =>
    have hs : step 1 (a,z) = ((shortcutStep a:ℤ),(((if Even a then 1 else 3)*z:ℕ):ℤ)) := by
      simp only [step, f, shortcutStep, Nat.even_iff]
      by_cases e : a%2=0
      · have h : (a:ℤ)%2=0 := by omega
        simp [h,e]
      · have h : (a:ℤ)%2≠0 := by omega
        simp [h,e]
    rw [Function.iterate_succ_apply,hs,ih,Function.iterate_succ_apply]
    have sl : shortcutSlope (d+1) a = (if Even a then 1 else 3)*shortcutSlope d (shortcutStep a) := rfl
    rw [sl]
    congr 2
    ring

theorem norm (g : Form) (ok : valid g) (r h : ℕ) :
    atBit (g.e+h) (initial g) ((2:ℤ)^g.e*r) = label r h g := by
  have e : ev 1 ((2:ℤ)^g.e*r) (initial g) = ((value g r:ℤ),((g.s/2^g.e:ℕ):ℤ)) := by
    unfold initial ev value
    simp only [Prod.mk.injEq, one_mul, Int.natCast_add, Int.natCast_mul, and_true]
    have q : (2:ℤ)^g.e*((g.s/2^g.e:ℕ):ℤ)=g.s := by exact_mod_cast (show 2^g.e*(g.s/2^g.e) = g.s from ok)
    rw [mul_right_comm,q]
  unfold atBit label
  rw [e,integer_iterate]

def U : ℤ := -1426592066454
def follows (r h : ℕ) (z : ℤ) := U = (D:ℤ)*r+2^h*z
def launch (g : Form) := probe g.e (initial g) D (2^g.e*U)

theorem signed {r h : ℕ} {z : ℤ} (eq : follows r h z)
    (g : Form) (ok : valid g) :
    (step D)^[h] (launch g) = ev D z (label r h g) := by
  have hb : (D:ℤ)%2=1 := by decide +kernel
  have ha : (2:ℤ)^g.e*U = (D:ℤ)*(2^g.e*r)+2^(g.e+h)*z := by
    unfold follows at eq
    rw [eq,pow_add]
    ring
  rw [← norm g ok]
  rw [← transport hb ha]
  unfold launch probe
  rw [← Function.iterate_add_apply,Nat.add_comm]

theorem labels_match {r h : ℕ} {g l : Form} (a : Match r h g l) :
    label r h g = label r h l := by
  obtain ⟨_,_,e,t⟩:=a
  rw [pow_add (2:ℕ) g.e,pow_add (2:ℕ) l.e,Nat.mul_div_mul_right _ _ (by positivity : 0 < (2:ℕ)^h),
    Nat.mul_div_mul_right _ _ (by positivity : 0 < (2:ℕ)^h)] at t
  unfold label
  rw [e,t]

#print axioms signed
#print axioms labels_match
def H : ℕ := 243
def R : ℕ := 10584602877781122191524175146281912599906937876229634495650369790874761870
def offset : ℤ := -634478616783
def inside : List ℕ := [6338244119689576537597027200530977730503822018471741127680019303463993380444731099973,57044197077206188838373244804778799574534398166245670149120173731175940424002579900964,513397773694855699545359203243009196170809583496211031342081563580583463816023219108747,513397773694855699545359203243009196170809583496211031342081563580583463816023219108774,513397773694855699545359203243009196170809583496211031342081563580583463816023219108819,1540193321084567098636077609729027588512428750488633094026244690741750391448069657326482,13861739889761103887724698487561248296611858754397697846236202216675753523032626915938376,693524264445185896004934784873158581340016284723115477101126680084627785040165522797430242409948547053780,195871736545580321240552400980359628506268335151341225623908377819163799182307654571195261821773236527458786008484660,428371487825184162553088100944046507543208848975983260439487622290511228811706840547204037604218068285552365000555953606,1285114463475552487659264302832139522629626546927949781318462866871533686435120521641612112812654204856657095001667860820,25294907984589299614597299272645002223918939323182835545691304608632397550102477227471851216491472714193581600917828504539742,75884723953767898843791897817935006671756817969548506637073913825897192650307431682415553649474418142580744802753485513619228,55319963762296798257124293509274619863710720299800861338426883179079053442074117696480938610466850825941362961207290939428417940]
theorem anchor : follows R H offset := by unfold follows; decide +kernel

def values : List ℤ := [1,2,-1,-5,-7,-10,-17,-25,-37,-55,-82,-41,-61,-91,-136,-68,-34]
def cycles := values.map fun i => (D:ℤ)*i

theorem clock : cycles.all (fun j => decide ((f D)^[66] j=j)) = true := by decide +kernel

def scalar (g : Form) : ℤ :=
  (D:ℤ) * point R H g +
  offset * ((point (R+2^H) H g : ℤ) - (point R H g:ℤ))

def good (g : Form) : Prop := valid g ∧ cycles.contains (scalar g)=true
instance (g : Form) : Decidable (good g) := by unfold good;infer_instance

theorem periodic {g : Form} (ok : good g) :
    returns D 65 ((step D)^[H] (launch g)) := by
  have eq : 2^(g.e+H)*(g.s/2^g.e) = g.s*2^H := by
    rw [pow_add,mul_right_comm,show 2^g.e*(g.s/2^g.e) = g.s from ok.1]
  have v : point (R+2^H) H g =
      point R H g + shortcutSlope (g.e+H) (value g R)*(g.s/2^g.e) := by
    have lift : value g (R+2^H) = value g R + 2^(g.e+H)*(g.s/2^g.e) := by
      rw [eq]
      unfold value
      ring
    unfold point
    rw [run_ok,run_ok,lift,shortcutIterate_add_pow]
  have ident : scalar g = ((step D)^[H] (launch g)).1 := by
    rw [signed anchor g ok.1]
    unfold scalar
    rw [v,Int.natCast_add,add_sub_cancel_left]
    unfold point
    rw [run_ok]
    rfl
  have c : scalar g ∈ cycles := by simpa using ok.2
  have rt := of_decide_eq_true (List.all_eq_true.mp clock _ c)
  rw [ident] at rt
  exact rt

def tag (g : Form) : Bool := inside.contains (point R H g)

theorem propagate {r h : ℕ} {z : ℤ} (eq : follows r h z)
    {g l : Form} (hg : good g) (hl : good l) (edge : Match r h g l) : tag g = tag l := by
  have early : (step D)^[h] (launch g) = (step D)^[h] (launch l) := by
    rw [signed eq g hg.1, signed eq l hl.1, labels_match edge]
  have late : (step D)^[H] (launch g) = (step D)^[H] (launch l) := by
    apply persist (periodic hg) (periodic hl) h
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.add_comm h H,
      Function.iterate_add_apply,Function.iterate_add_apply,early]
  rw [signed anchor g hg.1, signed anchor l hl.1] at late
  have lbl := RaySynchronousPivot.inject (show (D:ℤ)%2=1 by decide +kernel) offset late
  have exact0 := congrArg Prod.fst lbl
  change (shortcutStep^[g.e+H] (value g R) : ℤ) =
    (shortcutStep^[l.e+H] (value l R) : ℤ) at exact0
  have t:=Int.ofNat_inj.mp exact0
  unfold tag point
  rw [run_ok,run_ok,t]

def pairGood (i : ℕ) : Prop :=
  good (get i) ∧ good (upper (get i)) ∧ tag (get i) = tag (upper (get i))
instance (i : ℕ) : Decidable (pairGood i) := by unfold pairGood;infer_instance

theorem stock_test : (List.range 170).all (fun i => decide (pairGood i)) = true := by
  decide +kernel

theorem split_test : good start ∧ good (upper start) ∧ tag start ≠ tag (upper start) := by
  decide +kernel

theorem never {m r h : ℕ} (small : m ≤ 170) {z : ℤ} (eq : follows r h z) :
    ¬ path m r h := by
  rintro ⟨p,bounds,ok⟩
  apply split_test.2.2
  suffices aux : ∀ f, good f → check pool r h (upper start) f p=true →
      tag f=tag (upper start) from aux _ split_test.1 ok
  clear ok
  induction p with
  | nil =>
    intro f hf hit
    unfold check at hit
    exact propagate eq hf split_test.2.1 (of_decide_eq_true hit)
  | cons i rest ih =>
    intro f hf hit
    have hi:=bounds i (by simp)
    have h : pairGood (i/2) := of_decide_eq_true
      (List.all_eq_true.mp stock_test (i/2) (List.mem_range.mpr (by omega)))
    obtain ⟨sz,defn⟩:=indexed Ray29SecondPaths.agree_bank (i/2) (by omega)
    have sz' : i/2 < pool.size := by simpa [pool] using sz
    have port : pool[i/2] = get (i/2) := by
      simp only [Nat.zero_add] at defn
      simpa only [pool,List.getElem_toArray] using defn
    simp only [check,dite_eq_left sz',port,Bool.and_eq_true,decide_eq_true_eq] at hit
    have tail:=ih (fun j hj => bounds j (List.mem_cons_of_mem _ hj))
    cases b : (i%2==1) <;> simp [b,side] at hit
    · exact (propagate eq hf h.1 hit.1).trans (h.2.2.trans (tail _ h.2.1 hit.2))
    · exact (propagate eq hf h.2.1 hit.1).trans (h.2.2.symm.trans (tail _ h.1 hit.2))

#print axioms stock_test
#print axioms propagate
#print axioms never

/-- Prefix length, not a minimum over arbitrary subsets of the wallet. -/
theorem exact (m : ℕ) :
    (∃ r h : ℕ, ∃ z : ℤ, follows r h z ∧ path m r h) ↔ 171 ≤ m := by
  constructor
  · rintro ⟨r,h,z,eq,p⟩
    by_contra! bad
    exact never (by omega) eq p
  · intro enough
    exact ⟨pin,172,-513072680463,by unfold follows;decide +kernel,joins enough⟩

#print axioms exact

end
end CollatzConjecture.Ray29PinnedBarrier
