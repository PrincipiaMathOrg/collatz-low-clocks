import Collatz.Community.Ledger.PowerGate504Demand
/-!
# Shorter paths through physical H5 terminals

The certificate encodes a chain of the existing graph's calls.
For each hop it supplies the successive edge numbers, starting at the
actual owner. A zero digit stops at an earlier affordable claim. Any
primitive stops immediately. No value, price, orbit orientation or
parameter is trusted to the certificate. The checker recomputes them.
-/
namespace CollatzConjecture.PowerGate504Paths
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node)
open Row314CompFiveGraph (book Used)
open Row314CompFiveData (header header_bound)
open Row314GradedTerminalAudit (bounds_safe)
open Row314CommonRank (Guard Below parent)
open Row314BatchRetainedShield (stock K)
open Row314PrepaidFrontier (old)
open Row314OwnerFloorDiscount (Floor floor_mark)
open Row314CompFiveLocate (pick_spec)
open PowerThreadTernary (sub sub_value)
abbrev Inv (P : ℕ → Prop) := ∀ n, P n ↔ P (shortcutStep n)
open ThreeLowPairRank (Q)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private Residual Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
set_option maxRecDepth 95000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 4096


def rate : ℕ := 1354770306663094822377836791930948749359528166

theorem gain : 2^178*rate < K ∧ K < 2^179*rate := by decide +kernel

def fits (r : Form) (c : Claim) : Bool :=
  decide (c.fee*c.form.constant ≤ rate*r.constant ∧ c.fee*c.form.slope ≤ rate*r.slope)

def shrink : ℕ → ℕ → ℕ → Form
  | 0,x,b => ⟨x,b⟩
  | k+1,x,b => if b%2=0 then
      if x%2=0 then shrink k (x/2) (b/2) else shrink k ((3*x+1)/2) (3*(b/2))
    else ⟨x,b⟩

def norm (f : Form) : Form := shrink 160 f.constant f.slope

def down (d : Claim) (e : Edge) (w : Form) : Form :=
  sub ⟨offset d.form e.gate.form,stride d.form e.gate.form⟩ w

def readHop : ℕ → ℕ → ℕ → Form → Option (Claim × ℕ)
  | 0,_,_,_ => none
  | k+1,i,q,w =>
    if q%36=0 then
      match header i with
      | none => none
      | some d => some (⟨sub d.form w,d.fee⟩,q/36)
    else
      match book.get i with
      | none => none
      | some n =>
        match n.edges[q%36-1]? with
        | none => none
        | some e =>
          match e.prior with
          | none => some (⟨sub e.gate.form w,1⟩,q/36)
          | some a =>
            match n.deps[a]? with
            | none => none
            | some j =>
              match header j with
              | none => none
              | some d => readHop k j (q/36) (down d e w)

def link (f start : Form) : Option Form :=
  let a := norm f
  let b := norm (upper f)
  if start=a then some b else if start=b then some a else none

def go (r : Form) (i : ℕ) (target : Form) : ℕ → ℕ → Form → Bool
  | 0,_,_ => false
  | k+1,q,start =>
    if q=0 then decide (start=target)
    else
      match readHop 9 i q ⟨0,1⟩ with
      | none => false
      | some (c,t) =>
        if fits r c && decide (0<c.form.constant) then
          match link c.form start with
          | none => false
          | some finish => go r i target k t finish
        else false

def ok (i q : ℕ) : Bool :=
  match header i with
  | none => true
  | some d => decide (d.fee≤rate) ||
    (decide (0<d.form.constant) &&
      go d.form i (norm (upper d.form)) 92 q (norm d.form))


variable {P : ℕ → Prop} {z i q a j k : ℕ} {r w f : Form} {c d : Claim}

theorem shrink_iff (inv : Inv P) (z k x b : ℕ) :
    P (x+b*z) ↔ P (value (shrink k x b) z) := by
  induction k generalizing x b with
  | zero => rfl
  | succ k ih =>
    rw [shrink]
    by_cases even : b%2=0
    · obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero even
      have h : b*z=2*(v*z) := by rw [hv,Nat.mul_assoc]
      have hv' : b/2=v := by omega
      rw [ite_eq_left even,inv (x+b*z)]
      by_cases hx : x%2=0
      · rw [ite_eq_left hx,←ih,shortcutStep,hv',h,ite_eq_left (Nat.even_iff.mpr (by omega))]
        rw [show (x+2*(v*z))/2=x/2+v*z by omega]
      · rw [ite_eq_right hx,←ih,shortcutStep,hv',h,ite_eq_right (by rw [Nat.even_iff];omega)]
        rw [Nat.mul_assoc]
        rw [show (3*(x+2*(v*z))+1)/2=(3*x+1)/2+3*(v*z) by omega]
    rw [ite_eq_right even]
    rfl

theorem normalize (inv : Inv P) (f : Form) (z : ℕ) :
    P (value f z) ↔ P (value (norm f) z) :=
  shrink_iff inv z 160 f.constant f.slope

theorem price {r : Form} (fit : fits r c=true) (z : ℕ) :
    c.fee*value c.form z ≤ rate*value r z := by
  obtain ⟨a,b⟩:=of_decide_eq_true fit
  unfold value
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc c.fee,←Nat.mul_assoc rate]
  exact Nat.add_le_add a (Nat.mul_le_mul_right _ b)


theorem get_header {l : List ℕ}
    (defined : ∀ y ∈ l, (header y).isSome=true)
    (mem : l[a]?=some j) (hit : header j=some d) :
    (l.filterMap header)[a]?=some d := by
  induction l generalizing a with
  | nil => simp at mem
  | cons y ys ih =>
    have ready:=defined y List.mem_cons_self
    cases hh:header y with
    | none => simp [hh] at ready
    | some g =>
      rw [List.filterMap_cons_some hh]
      cases a with
      | zero =>
        have eq : y=j:=by simpa using mem
        subst j
        simp [Option.some.inj (hh.symm.trans hit)]
      | succ a =>
        exact ih (fun x h=>defined x (List.mem_cons_of_mem _ h)) (by simpa using mem)

def Paid (P : ℕ → Prop) (i z budget : ℕ) : Prop :=
  ∀ t, Used i z t → t≤budget → Q P t

theorem priced (inv : Inv P) (hit : header i=some d)
    (paid : Paid P i z (d.fee*value d.form z)) : Q P (value d.form z) :=
  Row314CompFiveGraph.pay inv hit z fun t used _ _ lim => paid t used lim

theorem read_sound {t : ℕ} (inv : Inv P) (ok : readHop k i q w=some (c,t))
    (paid : Paid P i (value w z) (c.fee*value c.form z)) : Q P (value c.form z) := by
  induction k generalizing i q w with
  | zero => simp [readHop] at ok
  | succ k ih =>
    rw [readHop] at ok
    split at ok
    · cases hd : header i with
      | none => simp [hd] at ok
      | some g =>
        simp only [hd,Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨rfl,rfl⟩:=ok
        dsimp only at paid ⊢
        rw [sub_value] at paid ⊢
        exact priced inv hd paid
    cases hn : book.get i with
    | none => simp [hn] at ok
    | some n =>
      simp only [hn] at ok
      cases he : n.edges[q%36-1]? with
      | none => simp [he] at ok
      | some e =>
        have edge:=List.mem_of_getElem? he
        simp only [he] at ok
        cases ref : e.prior with
        | none =>
          simp only [ref,Option.some.injEq,Prod.mk.injEq] at ok
          obtain ⟨rfl,rfl⟩:=ok
          dsimp only at paid ⊢
          rw [sub_value,one_mul] at paid
          rw [sub_value]
          exact paid _ (.primitive hn edge ref) le_rfl
        | some u =>
          simp only [ref] at ok
          cases hm : n.deps[u]? with
          | none => simp [hm] at ok
          | some y =>
            simp only [hm] at ok
            cases hg : header y with
            | none => simp [hg] at ok
            | some g =>
              simp only [hg] at ok
              have valid : n.Valid header i := by simpa using book.valid i n hn
              have dep : (n.claims header)[u]?=some g :=
                get_header (fun x h => (Bool.and_eq_true_iff.mp
                  (List.all_eq_true.mp valid.2.1 x h)).2) hm hg
              apply ih ok
              intro v used lim
              rw [down,sub_value] at used
              exact paid _ (.via hn edge ref dep (List.mem_of_getElem? hm) hg used) lim


theorem link_sound {a b : Form} (inv : Inv P) (pos : 0<f.constant)
    (ok : link f a=some b) (buy : Q P (value f z)) :
    P (value a z) ↔ P (value b z) := by
  have conn : P (value (norm f) z) ↔ P (value (norm (upper f)) z) := by
    rw [←normalize inv,←normalize inv (upper f),upper_value f z pos]
    exact buy
  unfold link at ok
  dsimp only at ok
  split at ok
  · rename_i eq
    rw [eq,← Option.some.inj ok]
    exact conn
  split at ok
  · rename_i eq
    rw [eq,← Option.some.inj ok]
    exact conn.symm
  contradiction

theorem go_sound {start target : Form} (inv : Inv P) (ok : go r i target k q start=true)
    (paid : Paid P i z (rate*value r z)) :
    P (value start z) ↔ P (value target z) := by
  induction k generalizing q start with
  | zero => simp [go] at ok
  | succ k ih =>
    rw [go] at ok
    split at ok
    · exact Iff.of_eq (congrArg (fun f => P (value f z)) (of_decide_eq_true ok))
    cases h : readHop 9 i q ⟨0,1⟩ with
    | none => simp [h] at ok
    | some pair =>
      rcases pair with ⟨g,t⟩
      simp only [h] at ok
      split at ok
      · rename_i checked
        obtain ⟨fit,p⟩:=Bool.and_eq_true_iff.mp checked
        have buy : Q P (value g.form z) := by
          apply read_sound inv h
          intro v used lim
          simp only [value,one_mul,zero_add] at used
          exact paid v used (lim.trans (price fit z))
        cases hn : link g.form start with
        | none => simp [hn] at ok
        | some b =>
          simp only [hn] at ok
          exact (link_sound inv (of_decide_eq_true p) hn buy).trans (ih ok)
      contradiction

theorem ok_sound (inv : Inv P) (hit : header i=some d) (good : ok i q=true)
    (paid : Paid P i z (rate*value d.form z)) : Q P (value d.form z) := by
  simp only [ok,hit] at good
  rcases Bool.or_eq_true_iff.mp good with small|big
  · exact priced inv hit fun t used lim => paid t used
      (lim.trans (Nat.mul_le_mul_right _ (of_decide_eq_true small)))
  obtain ⟨pos,path⟩:=Bool.and_eq_true_iff.mp big
  have equiv:=go_sound inv path paid
  rw [←normalize inv d.form,←normalize inv (upper d.form),
    upper_value d.form z (of_decide_eq_true pos)] at equiv
  exact equiv


def span (a b : ℕ) : Prop := ∀ i : ℕ, a ≤ i → i < b → ∃ q, ok i q=true

theorem pass {a b : ℕ} (data : Array ℕ)
    (cert : ((List.range (b-a)).all fun j => ok (a+j) (data[j]?.getD 0))=true) :
    span a b := by
  intro i lo hi
  refine ⟨data[i-a]?.getD 0,?_⟩
  have h := List.all_eq_true.mp cert (i-a) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le lo] using h

theorem glue {a b c : ℕ} (left : span a b) (right : span b c) : span a c := by
  intro i lo hi
  by_cases h : i<b
  · exact left i lo h
  exact right i (le_of_not_gt h) hi

private theorem g0 : span 0 200 :=
  pass #[] (by decide +kernel)

private theorem g1 : span 200 400 :=
  pass #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2f89926e1fd44bacf50b4e07730adcbb0616070538abc366a579] (by decide +kernel)

private theorem g2 : span 400 600 :=
  pass #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x37743fe34054377566ff62769ba2a107a637ca5b09] (by decide +kernel)

private theorem g3 : span 600 800 :=
  pass #[] (by decide +kernel)

private theorem g4 : span 800 1000 :=
  pass #[] (by decide +kernel)

private theorem g5 : span 1000 1200 :=
  pass #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x53678fc559231e194c1b9c40e94cd76eb685a7d0002b8b66123c6fcc55fc701527c4779] (by decide +kernel)

private theorem g6 : span 1200 1400 :=
  pass #[0,0,0,0,0,0,0,0,0,0,0,0x6f06c5e667b1061ac5363c09a9ad63c788157a941612a1321888c99cd1834e1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x61f16166abeaa2afee6b96b998699f3bda590a9951ee63ae0f05e6d736b756df9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x27859df2b80748fe0235b31f067258fb8ca5a7c7c4a447b8dfbb44d2dedb2e4b09] (by decide +kernel)

private theorem g7 : span 1400 1600 :=
  pass #[11127596041,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xbc37841b7c634b465106bae676fac059696d127188df7899536379,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x8251702aba7929e3fa8c0b56e34209] (by decide +kernel)

private theorem g8 : span 1600 1800 :=
  pass #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xfa632a5508d4168832d5472eeb38c885ded17a9fb6816e123c64695685c0d13ff6992b09,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x115e00dc012b5a3f55e9d017dd51f9d6bb2ae88ed4d2d79] (by decide +kernel)

private theorem g9 : span 1800 2000 :=
  pass #[0,0,0,0x2efee79e32dd318e12faf8308598e9aec3019bb9ddf39279b99be14a65279,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xaf711887322e7c55d1b61e08e32e7f2daa50bfacb6ef66687fe1988a00779b419009,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x11f89034dcc198d4202d9] (by decide +kernel)

private theorem g10 : span 2000 2200 :=
  pass #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x19b815329da733a52f39983c5ccd9ed06a3d80d96016e0822e87e7783cb2758a9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1bc7a4c06fe50287da46164fa329c928c63c79,0,0,0,0,0,0x222294c45a1595c3262e1a504f37bd2d79,0,0,0,0,0x83d3d98114d9d0420635eecc34c59c05f596a579,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d3f7f5944bc047b6859fd106af59020d9,0,0x6429850e73c57ffa136e2381a19f709,0x6986f3e1a668b39d4d45d3d2d79,0,0,0,0,0x37d5bf369807a4eef55a83e3b53edd4733f0093e69a08b1382a69f779,0,0x1089ecd774eb05d3f650de15d2994feeae7b1a2b9c0ed9464c125dcfd8749dbb9dc6d7a4e1d6af0d59596ecd779,0,0,0,0x217171cf3474354ca9c3f8160e0f7b39e0324d3e7352407f77ad0d78e9b233b21b7961c9a7fb09,0,0,0,0,0,0,0,0,0,0,0,0,0,0xc37da15b31d9c75a96440eff3c4e13032c0144b73f2efde20bd0ccb1223dff97c79,0,0,0,0,0,0,0,0,0x64294ffd9a9b2a636df0e99c378fb09,0x52a31dd176ab44885cd55e95bff8f09,0,0,0,0,0,0x21714cb6dfa55178263b2df66c59021052962a8e750e0f9a770d403290f73857af6aa79f021eb9] (by decide +kernel)

private theorem g11 : span 2200 2400 :=
  pass #[0,0x2080d197704e5edfd3db8c7a26ca64166e4576660271c1f60b04cab766869,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1c95e85c8c70fdb0d6a82701dc76789a6e77bcefb9898d6ff00ca704cca4338f507caa709cdaa0f81d95cd9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1073d84ef88739009,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x147f023e02acd2cbd802096449bcb221633723e2e9b571e4c14a6c20372832ddce35f35c79,0,0,0,0,0,0,0,0,0,0,0x474e25d9cc91235eba553410de0e59d4779,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2e751edcfd7da040a23b480e13ced2779] (by decide +kernel)

private theorem g12 : span 2400 2600 :=
  pass #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1fb921787229eaac7d657ee150698e517d0a2fcc9a67c17ab87574cdf40e1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1ed0ebe222dc855b007cd6390a3acd947cd79,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd4dbc813cc50e1f805dddb9,0,0,0,0,0,0,0,0,0,0,0,0x3eb97c60e5dd55d94f0dbd6bb5bec72d472621c974b7765f926e0ec72432c6b7ba9188741336351b035bf309] (by decide +kernel)

private theorem g13 : span 2600 2800 :=
  pass #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x4da0a4a4017b72b218baa693d67cf90cd1e9fb979,0,0,0,0xb0774c6d4ec1356bf96593f25b9a5cdebcaf2d754c711b8950f7d9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x38694afa85a2a6bf1137598ce1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x896ac19446f05ac7dd48f6dd622193826e55d310b726b0aad4901db4368fb18a4cace6c960694709] (by decide +kernel)

private theorem g14 : span 2800 3000 :=
  pass #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x4d1a003b3ce9437e3f616c4925b85a6548ffabd9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x43c15290f95d52a336e8a19c095bcf666886d44e4e1b6fcb1fa9167dd405906869,0,0xde30676673784ded585d9936556190bc0e8803456b5,0,0,0x710039a04eb5004999c47a8e535d08187c6a91920e62144c7a8d05b207ea3e379,0x1105feda2754698106bbd59a37b9b55309,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x4cc97cd3c11f704932c86d6fce2d017e379,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x37a37853930984c8a7155d92d0ea090c7079de333e7e15a247b09] (by decide +kernel)

private theorem g15 : span 3000 3200 :=
  pass #[0,0,0xb720e487befcebf0467da69f8705919094dc0ea5d118097ca08e6a3d62ea189a9bd2bf7d9,0xf1c9856e3a30e10cdd0cbffa74b02eeaf2896d5cfe3dae2d21,0xb720e487befcebf0467da69f8705919094dc0ea5d118097ca08e6a3d62ea189a9bd2bf7d9,0,0,0,0,0x40c48d5b2d7f6b8c5b57621e0b9,0,0,0,0,0,0,0,0,0,0x1a88382e4382af924bfb09,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x32bc125e64b10099a50efb3dc17711c2d1e0309,0,0,0,0,0,0x2edcbd9c1f0d41638d3725c7c45c7dc2bd48309,0,0,0,0,0,0x10f4e915638dcd7be0d4d9f8212b2df5b4c108b11c8a1a252b8799c10ae8375368b5bf309,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x58ec48ae4acf28d0b08a94654aebbf7e4dd3567ae620c542dd7c5cc1fc0c802da61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x4747a0708f85deffe182e66cf49fc01f93113c38804eb0b739009,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x57cd2539599211ec9bd21d4596de04eb0b739009,0,0,0,0,0,0,0,0x21026aa36c30b063ccf3e8fc80cabe1a6ce6887c31c640997b57e379,0x150271edfe6e7f679,0,0,0,0,0,0,0,0,0,0,0x173414f92962b25914805487bf52954eed67317b35d66cfc89,0,0x173414f92962b25914805487bf52954eed67317b35d66cfc89,0,0,0,0,0,0,0,0,0,0,0,0,0,0xbe7fa15bcf9892c89b3396d04578e909,0x54b7ce52145f59894ed76d04578e909,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x563a2a9cee4816044418987b8d6102fa1eb9,0,0,0,0xe972f4211c088ae941439b09] (by decide +kernel)

private theorem g16 : span 3200 3400 :=
  pass #[0,0,0,0,0,0,0,0,0,0x5b077e070a874e9631499af4f65de52990eca611a933742f006e9481e9416893979,0x5b077e070a874e9631499af4f65de52990eca611a933742f006e9481e9416893979,0x17ecbe1efaafc23ad6793adcdb4379,0,0,0,0,0,0,0,0,0,0,0,0x2e1d2becebfd9ade4bf8b9,0,0,0,0x1d3f9d48e583da621ff47a7ac405991e09,0,0,0x4654debc0fc05a0d358a6fdc99a60f7bd66a579,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2c7f41397846f0e20c1388a4e388ab6a300273b1eb9,0,0,0,0,0,0,0,0x61db31ed69f9bb782f5087d08534d8644d75adbd9064c99a143950e8335ab1b6093d7509fb2c58b94e85379c25f6c90156c0b9,0x43bf96c99c26bf3a535546002d1e925a98b7265066670adb5f88e77b3cff1fb07dbeeb173c72e56baa16e33de40c5684c4233c054b89f9,0,0,0,0,0,0,0,0xa573e4ce679,0,0,0,0,0,0,0,0,0xd0695b87fc2e7341ebf0d4314276b7461e360f1c443c2bb60273332d971126f3b09,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1f324575f702254c71015739ccd7a490b3c0b09,0x544599663bc7269806603865b69b91140b9805b505907adb14fcb8688e4aaf4dbf61d2c660c4964867c85cfe1,0x4fcadad5d6cda8985f846f7b457f17a82f42c34bae13c73fafab9b7709,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x44fa255560ff24d45d077315a0cf3ed9,0,0,0,0,0x1c32d2254756ee6e1d146985cddaf90d6dd5fb66b25d8651a59818ac94679,0,0,0,0,0,0,0x2818546934b1a40009,0,0,0,0,0,0,0,0,0,0,0,0,0,0x5afa5977c60d72a57c90bd9] (by decide +kernel)

private theorem g17 : span 3400 3462 :=
  pass #[0,0x69733aa1b781aef7f2fcf8dd284f05a134fb800d0af58f63947b53cf13b9be8481b2733e1e5066612c55033ff6b28d004cba3c0d68179,0,0,0,0x81e44ea0b6cbd5c6f66189c89d8d6ab1b65e5cc5d5d256128f553c18e6a21d7ae25214c5f5bb1099fc6c00b2f0485579,0,0,0x3edc19a327cf327037ab91b3c3c4215074d5d118679f50af77ceb3d542c63db2ece63ede1042570bb899c4ab1a6d7b785e3303551f1945da772736de71d4218bafd6d41ababd9,0,0,0,0,0,0,0,0x20af6550e09f4e55dd587fd3118599e7bd396d3974dbf49f62ad7093534ac2dc16b420e06cee952fd0f5b2d594476ca2c89b02e10f939bbee590bfce47484984779,0,0,0,0,0,0xffbf49f96f512c157bfa5e49936f60df253ed2f8fa0642eb92a1f0c10d0df248a55a3e93b57b0f04478d12674b50b0fb3819b3c0c0f8496b10683a0705facbcc53a579,0,0,0,0,0,0,0,0x29156aec04b1425186a5b498b26779,0xa30cc0b85192a0e92508e79,0,0,0,0,0,0x4742d4106b8ef218a2aa0a0a0224b1e3c79,0,0,0xab6d89e1c0b6f90088e1b7745a62590a2484393e2c97dfc47c094b2b09,0,0x2ef20f7be5f2fbb2b06967a090d8eb0bf886ed90139f06f76955ffb65ce6dcb78ddd8eed79,0,0,0,0x2ebd7b9b0509ac76041941b4b21a57eb0d0a42796607b67df920d8698f49ea1cee10375579,0,0,0,0x497e4b4243873b1fab1c77271852b13ea9a7b4b664924dd7f81618bc5323926544837d15c0e6024d8e93fe36d832395e5efa11df83371a6de9e06db1d1fb6c329579,0,0,0xcad23bb7776ceb88f018e3541ef5a15d42a4afedf0fa33686eec56dfd86a69a3582ae1141779,0x2daaab860a2b7345d5660fe8e2aeacd8ee4625ea943225792d79437155d410ba725579,0x318f76247031850d524c7cac287e58c778cf9ba9700079979f6d1508d31b94d8136121e756b89a9ee6f842d6483af6ece44c3ce19,0x32b5b2907c64b5f65a51469753952cba458dba1726c078edda79,0xdb147b5e40a1d65a2148d43028c23424e66f87e071bd70ba725579,0x360bbe455dd9858edda94e6827fc07a05284779,0x30000ee6d5ac82733ab9e57670fed4395d4627323b47532aade5396282fc61bd4698398debb5f59fca0dd73b1303fb6f9ad379,0,0x39e37bac22491ced6336e5654c3ecb332c3f6ece44c3ce19] (by decide +kernel)

private theorem g18 : span 3462 3508 :=
  pass #[0x2daaab860a2b7345d5660fe8e2aeacd8ee4625ea943225792d79437155d410ba725579,0xca34906add976ce1ba7bc36379,0x2810339f0edbc77427e935752897266d1062dc56ce9e57a29164996f764a13fe8c19f75579,0,0x14d290eca89056ee2e1332b3c92af7b5399c79,0x495c866ab3e73431840ab99b28df51d63e233f4439cb13802a5b15f20ae192fc967228fc70bcf9195e9f9a9e3552ec6377ac16484800f32369cefec95bf167ff34227b5a5f709,0,0,0,0,0x212b6429797ce53cc66cb5f8b851c1d74192ddb1141b367fa4ef9284cd817467e1fa12ea4bec9206bf2f079,0,0,0,0,0,0x5c3bb7f24d6764824e3d79,0,0x59693e248e07e5dc14003d34a26d5ab3960eac81da5c8c826453c7dc6f4638aff2392a4e327dc3d433ce0c082890d2779,0,0x11141a4527e56d9ebf0be5f79,0x489bcd397ebdbe2089538d399da6707bb8ec4cc0879163b37c23e83c4180e0eb293eb2bfb09,0x4b100c92c8d4c9d001fc5ade1e32c3170fda4693be5b544a077a8c9e0ee2fad53f0e58754afc70df15c80b79,0,0,0,0x85e37439d8bb39a4defd780c2744268edabff7b2453f2bf1e5f430cc43cffcff26d3bc709a4dc6ea84075073054e539beca404fbac3ce19,0,0x15fca94f10fc65dfd91654a4714065a3618240fd1e65a71a557f2f9679e4cfd38f7df440ffd279b481dc8fc8019547d27dc4cd8d7bb0054c9,0,0x3cb694c0887cda1e221a09,0,0,0x4879f54423cac4912990f75d1df4c8c68821500e81ac51714d1929e8d10bfaa208ae528cec142d672fd0abeea20291c25fc555cc1ed480521b3b32e25130415b570882c6fc625ab75411c000b04463e7fbd77ded27b97cdcd008e908dc076216ae66800ad84dbd2434acb8168209b997233b102186ac44e4234b8a39e6e585002a713c4f4b376899699865f52f4a7b849e3bf55d344d87ade5d63e4a70f306f2c9,0,0x1355351d514f367e96ad3f4df3b09,0,0xb90e5daafedeee65797bcb79952aac85f309,0x78811f54fe73e5ae10be208266b21d74f9d48470b785240853ec23a9ddab0cddc712df9,0x21fceab6603fafd9f481f9e516d63a183db47d667feda31e474570e05239ce42878c468f06963c3d1d947e52e3f308ecff3072877571cce7229d3b82e8564a77b47184780bb7545cfa105f2632cd001c5f309,0,0,0,0,0,0x41a983b43f9add0efc90f80a09] (by decide +kernel)

private theorem g19 : span 3508 3576 :=
  pass #[0,0xcb31083c42122d8c2dfb2d8ad716aafd1109fd28b89fb1edfbe345cd88f73ea6c4c8197fe87c516887a26dfde61f68c7a13e3b3a3b10286e85e928c3c7032e979,0,0x7700142ead5ed0a3e24fa20f379,0,0x2fcd9eb0e853230ad89739ee4e38dfc71e0d9700ba27fbdde69a9394a93709,0,0,0,0x3cec8ff9963f533ffb4e56b6c762418ec3ac83f528b019b885541f709,0,0x191628ba93989169ad621c11cf38ab20666b5d0ea257709,0x191628ba93989169ad621c11cf38ab20666b5d0ea257709,0,0,0x642025d140b26dc8c65f6e502123fea536ea0fd24c5f79ce1,0x10861236ab1408181c008ee7a53285c311df089f6b91017e379,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x34e5770db08cb8ebf0170e6379,0,0,0,0,0x33b083ee6a61c1c115bf800875eada751558afd2dff37183a04771cc3a021ecbb238984c26f64e1,0,0,0,0x15ba44865a1cacc3bee905b30bd105e4a97f2c0f2073900ed1510b0b9,0,0x1d52ef47a27e3d8690eb5d5ef66fb2d8c140a36aeb20f31c48ffabd9,0x5caae271e8ada090b6c2c79e67859201ad36aeb20f31c48ffabd9,0x5caae271e8ada090b6c2c79e67859201ad36aeb20f31c48ffabd9,0,0,0,0,0,0,0,0x826189281755dcfda7cd047991ed6b55abfbacda93dacaf89366b28a6ff8f247422513106379,0xf3acd1d57cd6fa6a9acd4f18c7257e1bfabd9,0x11e91ed5a2c2843713bf59ebb2f9a3aa1659986912036e11a03c13b1ce19f6ffe30945b5efd4dd03f9f39,0x2faf075c7bf7bbf765293cc0a5ef35b3c875d890b91071d2a58470e8160785ad90026e620463ecd160d5924d98d846c79,0x2faf075c7bf7bbf765293cc0a5ef35b3c875d890b91071d2a58470e8160785ad90026e620463ecd160d5924d98d846c79,0x37a316b3e8c6be090ee55f5a814cbf0844cd57e2fd764f6846c79] (by decide +kernel)

private theorem g20 : span 3576 3647 :=
  pass #[0,0,0,0,0,0,0x3cf8c3c526646cb13977047b09,0x3cf8c3c526646cb13977047b09,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d242cab807835392967efb6b0441c27377491c208ff2884c0d970a9606efcb9d5095b40454eba1fa20773400b19f709,0,0,0,0,0,0,0,0,0,0,0,0,0x5f1a1f1d0cf0383bf5e102a43a8d06246a1f8304cb7d225ae49803e3fd7d8a329835e4a70d0fad09,0x5f1a1f1d0cf0383bf5e102a43a8d06246a1f8304cb7d225ae49803e3fd7d8a329835e4a70d0fad09,0xf82712e97257b59370fe407e0e49592bf9869255d75a53d8c1f6e6c6cacf866dffbf50dad4b2f784e7a1f93b49803e3fd7d8a329835e4a70d0fad09,0x2d2af867e52604edc82a38c1858cf5f423457fc241136ba7347591756a35710e79,0x2d2af867e52604edc82a38c1858cf5f423457fc241136ba7347591756a35710e79,0x2d2af867e52604edc82a38c1858cf5f423457fc241136ba7347591756a35710e79,0x2d2af867e52604edc82a38c1858cf5f423457fc241136ba7347591756a35710e79,0x2d2af867e52604edc82a38c1858cf5f423457fc241136ba7347591756a35710e79,0x2d2af867e52604edc82a38c1858cf5f423457fc241136ba7347591756a35710e79,0,0,0xa056091537332ecf82390b4998746d0bf309,0,0x412d9176c3da68977a3cb970dffa2091911d3b30917e65f57be02872373dbd502b80b2dcb79322bedd9411f2b022e9bc4ac86d71946cb28462a20c65,0x653003db1a82f71c8beb2a8e9d5355c0dfa476d21,0x653003db1a82f71c8beb2a8e9d5355c0dfa476d21,0,0,0,0,0,0xce5e7fe9b7eaede4dd3935091bd136e446b3467fcc426d2779,0,0x2ca53d38567aebcff424d07cde1b444a5684dfe9951ba9f746cd311e017c1d79,0,0,0,0xdf2eaf1091be8c20d9c1099a7a73cd49f37b126dc610a5f972b32ab1f7c1c24a8a9aed141a274bdb281779,0,0x2b81af48fe422a2db6a4d0066d2fb74285bcbb8ed6090b9e2b9c90c4896c036d0f0df5389a2e59d4779] (by decide +kernel)

private theorem g21 : span 3647 3750 :=
  pass #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xc0c0a03d4fe8ea70896da07d124c73ca2272e8309,0xc0c0a03d4fe8ea70896da07d124c73ca2272e8309,0xc0c0a03d4fe8ea70896da07d124c73ca2272e8309,0xc0c0a03d4fe8ea70896da07d124c73ca2272e8309,0xc0c0a03d4fe8ea70896da07d124c73ca2272e8309,0xc0c0a03d4fe8ea70896da07d124c73ca2272e8309,0,0x7d03a16af347bb8a477a739d8cf425148309,0,0,0,0x458c8233af043e26f6d151609bc36e54bf0a168b1b278b6306c79,0x458c8233af043e26f6d151609bc36e54bf0a168b1b278b6306c79,0x458c8233af043e26f6d151609bc36e54bf0a168b1b278b6306c79,0,0,0,0,0,0x3236978b6e3bcce2a527440a7fc19548309,0,0,0,0x1b13ce361efef35c48cd4ec6c249482b3996f14d20fbe1f6c172dc79,0,0,0,0,0x1fb921787229eaac7d657ee150698e517d0a2fcc9a67c17ab87574cdf40e1,0,0,0,0,0,0,0,0,0,0,0,0x739aceaff963987f2b1bc40c596a579,0,0,0,0,0,0,0,0,0,0,0,0x41a5abf6f6e2477bbb89484de4f1c6cae8965ff90ec59d537c92cccb298309,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x356d04135402138ec3c1ff033660ff87b1780c7f09548309,0,0,0,0xba2e4fba0686de45ff8a3d1c22b9e6d0da87cd6dc2dba01903d9dd45819c016bfbf185c014ea5c5ab2d79,0,0,0,0x114e4a6bc36da253002fb09,0,0x11910e97e5c8365f81cb9,0,0x7822aef998edd7a08cb09] (by decide +kernel)

private theorem g22 : span 3750 3950 :=
  pass #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xafd7ec9593b5347d9360424a6ade2ff1f0efc48acfd8f74309,0,0x3bb22b3e4b700c849ae3039,0x125e9a99b29314f7bd1394de5d52e5da361f40b676154c89fc7d80e9f2025cb63016f7cbdfc30c85593d9,0,0,0,0,0,0,0,0,0,0,0x36ad6edf686f8b17f3f1ef80f356467442a6379,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1e1c1fc56b3c406c1295c712f762cb5be02ff5ba630f1edc69fa874ed0f30a6bd78d681cb6e7dbc36c5901f92569f41ff822521168ce1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd33d7cc0c08f9cb31af4fc08a7cef36c4fd832015dba38f499df679,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1190a9974dd3ef8d1d0a5bdc113a7f8a0556c946c3b8e14d1669c543b13b17309] (by decide +kernel)

private theorem g23 : span 3950 4081 :=
  pass #[0,0,0,0,0xea37f924158afd524e79,0,0,0x11908f166fc58b9a34309,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x282b164aea0fbf3fadf099d278dac64f4e10b9d45ac55f710c62f8b5909141dd0ecd83bab4d459d4779,0,0,0x2dafb3016dc2c33f12d077ac6a33f5201be3f0c5da72f380b059644a697a928bae73bd9fc0ae1141779,0x18e439cc8115dc2cc8abb79c4b3d93de835c92d01380e34f50e15b309,0,0,0,0,0,0,0x16f91e2e3fb7ea3d3c3c68f152e9d0f29e6bb3ea46b3c151ee5fd09db0f19823f9fc0ae0b06c79,0,0,0,0,0,0,0x10793abb52bc0ddd3a5b499b1dfc231e637ba5bf9148ed724a067b2e0fc6d1510b0b9,0,0,0,0,0x1ac9f2b0e92cdac9d4c67a9b41bdc1c1f9,0x474e1e49183319e8579dd9da929bdc1c1f9,0,0,0,0,0,0,0x93fa58ac89023562904247683d5ca144bd21,0,0,0,0,0x5a6a495be359e0bb5f5dd4c494b01b2f3ff5818a1cd0efc7854b9,0,0,0,0,0,0,0,0x4f0c658da043f4b142651ded1907f02b837f5409a76eca287a468260c084c8f309,0,0,0,0,0,0x4591971ae218c10d7282747e6043b04af26a9fc911277bccc8fec776f5ac5e4fe4bd81990f7c848309,0,0,0x859f1e39595bf541bbad54b9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x37d5bdde03dcfb3aff7822d72e82a52d3b5c780da4d2877927f94f309,0,0,0,0,0,0x4488cb0f12d1511c6c1f515259d8b405b0d68309,0x2503afef39a3b1b09,0x69e0c267118290fbc412ed3fd447f9c26e79fe4a4296a32a0ba5f709,0,0x17205637c63c5dc322df55653677885cef19f18831ed191af902dc4a76e347709,0,0,0,0,0,0,0,0,0,0,0,0,0,0x25f31c71593547d2504565be7f6004eade4b25f5b09] (by decide +kernel)

private theorem g24 : span 4081 4149 :=
  pass #[0xb1a3dde7fdc62a68cf7671ea72165624250339009,0,0x1808a996db99c0ad133c1cb0be130bf309,0,0,0,0,0,0x69067eca43f633a64d98c1ca1c939cdf2158134bfe33a5571b35c896910d8ecd152da4d71a2fb65906795f37715ef359141779,0,0,0,0x3e786e86bb60b6eacf0a7e53029bacdd7d56c2fc4779,0,0xa7ac049bb043659a8c68a106b28b0ebac37cebfb2c13911cc4cab04ed79eb90383e82efd437cb593cca1159f5b09,0x15eb2a5ee14d67a0b3da9f7d9e8cd8f309,0,0,0,0x6b8e70de65422fcfaa1d70907b07e4539b71ad401523336a78f7e59fc58fb09,0,0x9db90fa14a60a0df3ab42e7b12d6d88365bff505018639,0,0,0,0xa632164c9233493c329ab3490b09,0,0x9ffaef43bc953ebb10322824ba82337384fd58b0b0a68d869ed300cb39,0xc98951410ea2d18e0f8040a579,0,0x6f08d423cd41805084dd434f9ab8ae613cf195280556b80470eca4f7739009,0x21024291affef96ccdf1f146a3fc986f89bd8605090a6a59cfb9f309,0,0,0,0x543b8a19ca512b1eecae57328f6f31a06db9,0,0,0,0,0x8cb4b9e03247faa7623fdb8da29c79,0,0x2d93a68f02dd59caca49e19bd792d4779,0x49221a20ace2680d26f3ebf9385bbbee145d104aeadb350f65cb472a6c0b09,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x288c71d9c07276b345db29e285bfe9a97539ea3ccfc6aa61c40056379,0x93081cde6942d21,0,0,0x3bf82a3f493639a86dcd76fa91e9234bfa7a63ed166d50f227be02dff4bcfe24d24ad3bd0c3868a0b1ca7e362f309] (by decide +kernel)

private theorem g25 : span 4149 4241 :=
  pass #[0xb33b09c4508230f9613fa4ce4b27d225e6ab26c6e5fcd1afe36013752250126c309,0,0,0,0,0xcf7b734b90c6abc4709abec2418e18a889711fc47d6d784cd96ac4bf309,0x143b8425d2cb2bd414aa688b9b8f00bb136548daa18195688df99c79,0,0,0,0,0,0,0x3bf82a3f493639a86dcd76fa91e9234bfa7a63ed166d50f227be02dff4bcfe24d24ad3bd0c3868a0b1ca7e362f309,0,0,0,0,0,0,0xb33b09c4508230f9613fa4ce4b27d225e6ab26c6e5fcd1afe36013752250126c309,0,0,0x600d945ccbc5004db2a51f37df7e3fd1aa5156cf75521,0,0,0,0,0,0,0,0,0xb67ee2c4d65c6e9a80ace7bc9abd9,0,0,0xb0774846483529dd6c1d0162517aab498bf8c29c92ed67fa2a7b09,0,0x197341e36555bbc8f5e7c242b77b8429a36355ba2c0c5fe79739a27456bc12d08a7909b9b7e80776d16406c0b09,0,0,0,0,0,0,0,0x8fc46e7dc48a54ec3d2e09bd513c79,0,0,0,0x2936077ffc7ff41534f600690e3c5b7c8066c9f8322818020b09,0,0,0,0x45b0638c2411298e5bd9d6608aafed14d98569def8eccae4b0d9a570dfcf1cd457bdee3dea49172ba0c9ad79,0,0xa0ad182c05cf688fe479721b8bd9d1e21734aed5edbafd8886d3c9ad1865e1c4805879,0x1015f4388040e421b2aa280e6026b1d406959422ace3f0be0f75e786d3c9ad1865e1c4805879,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1a0b4bcf3a18b198309,0x3175c2d9e16ee5f990da2565a171bc076680c5e99aa6112796b502dbe752250126c309,0,0xf1c98598b5d92d2f697ca1996cfb837dc6df351343853e5f79,0,0,0,0,0,0,0,0x411c5e2bcb33d7c9152a23bed5ab175b63fa105ba561e9c6aae876105f309,0x6715d17853dfd6a03f2f793238b774d00e880f86e39,0,0,0,0,0,0,0,0,0x1bdbeb0f545da1be42170ef9978b31eedf1125579] (by decide +kernel)

private theorem g26 : span 4241 4304 :=
  pass #[0,0,0,0x2cc009aa29792adcd61b12d626cc1d88b5130384049f34c49dc472ceba1ee85626de393b7c5cc7370cda9da91bfc22c6aa47ca0b3f19d0d9ceacf482b1d47871e16e72597f09f3b09,0,0,0,0,0x44bb8d5178203189a03738f8fc170263c26770ccb690b0d1477befd775579,0,0,0,0,0,0,0,0,0,0x18abc541ac337a1fb35bc1e104e7cbf0cfac91bc5a4f47b191df00962ab132822ebca9,0x18abc541ac337a1fb35bc1e104e7cbf0cfac91bc5a4f47b191df00962ab132822ebca9,0,0,0,0,0,0,0x1962399fd632a8bc8196c60b38faa2e284cb09,0,0x94f0b5de7e116eba0c5795ba89ca65e204cd373e13530407e249989cfb3dea3a265979c465ce6379,0,0,0,0,0,0,0,0,0,0,0x1b7dab62b7a877c1554144a19c0182d5634e85040db164db4efa7edf818779dd2a579,0,0xf2bba17f6de6529667ab36dc61557709,0x1939f48f64663b402afd1731fc0fb5193a301c5b5,0,0x3371f83352526cbcadab0e72efef083af0b06c79,0,0x125d4d4a90e4d208a8118e4c1c9f4fd3f2772ef72a5aa63e717ca4a81635cb31375d783181a2d3d221ed8b9a82ab9f89c936d44ab72d1820b0cff09702ba82bf309,0x69a3a4520aecc48e119c348faf9849f6f87af00298bab62db7f745fcde04707e8b7fdf5f10219309,0xd03a057c4a31d20fc5cf08f16e3d27be16c243d84f30aef379e2e9ddf9e8e287ad293edd074070e3987af76e4302a19a664b4cfa203c79,0,0x38a238cf8527129ce08bfbea29e1e69625e36ee7e2df48bba92b98e400689d8fc3afc328248258176aae8cdd4af7eea0622c6f42416b93ffce6871a5f05c37f9,0,0x2ac8edad39fc55d27de6beb39e9a02bf309,0,0x6dc4687a055a673baf88dbb920dc1280a2b2365acce2fc63278b25ef0828ddcc47f428a46a057408d02ed4ff8de0ae8307c67ce16a406de5b6cedd556497c309,0,0x7b54d5e6c37b3832382845d5bc1050e86df9,0xed6ef68ef131ecbbf42e3c2ae979,0,0x307e59526e844d53e704467e23b40c74ed3b966bb4949dd92d33eb49dd7670e5b36135b1f202a03bab50a648806653248c104c8fbddcd08698ab820773e7c5cadd9de663c0d8c7e2575551e63cffb340309,0,0,0xd17a59602676379] (by decide +kernel)

private theorem g27 : span 4304 4330 :=
  pass #[0x1b0aad4bc8efb6fcd093b6f8ac79,0,0x171374d791b9742d1dbc2cc9fab9124044a8d882201351bc43e827ed3bd0eb9fc05278b2ae3fd79,0,0x1fbd0e299b5bdb2a5ac2ccfa9888e3d3248b18f78e5b82cae67dcd5f98e8f0ca0b79,0,0x22f5c31cab22fa3111eb7354b8d99313dfbe6625863085990048ce37c940be5580e1,0x4d038b4ae5275233f4489575d25e779,0x539d709bbab8d2e3dfce2b579,0x1acd99d922a2346f56cdaec7952779,0x2188130b4ef768d0419c941303ed2a4e93122a676e8121cbcffc34f89a0642bf87391a8dbf4c820dfd7f3b9ffb448101679,0x63e70c36a38fb85dd0fe3b3a5def0f490d546eacc49019e79769b3fde95db98293c69832c92ce9aab0aa7b646b4be71a546252371dbfc474aa59e15f3d7abcf641eb51afc579,0,0x4021a5aa597523ab08e88bec73e46f54fdde2194d4df3c6db9f39,0x1d56d5a45e0a10cdd2a770681d3bbff0f00031d1967bcd3dbb9d2379,0x32be38e6e85eca859e59a2cb6b35cc24f80d24588b9e292a2b09,0x13174f81f6bc9ef38f7c55a7330f625c3fa09a6e53e45803dc7a9c3584979,0x99eec2694cd7f04283cbb2c68bcfd5007d532e92d5506da923db76629a995edfb332feabfaf9d6b7dfb9bc7ab72afe3e57c0b09,0,0xcc1bafe1c14e7292ab118d2c0ba03dbe46e55fc967e24890337414af2e712d765a9870103be465948a89aebaf1cc1e728f47d56a61d08979192dd189621c3427902f09,0x2c8f7c8c6c2748d5bca7bf467c17cf02767cc55c98451f979b6c46d79,0x46161f73425c2d600ada635c20c011094c4a3cdb49f395e9bf2ff2cca3c48803e5e93bbf15d1b4435303a34f742a0fbe6b767304550cc1f5a95d8df779,0x44571ee7302c1d11b6e8452458d5cbda15013f2fa1085bc47bb5b2caf4d5cb7db031490ac6dba584d06dad8c9af69c60d0e18f6522515f8031c1861121,0,0x52a37c6c3ad19d8bad067d2a78fabd9,0x37019be7715674b18d39e7e93a77b35ce858c890e0e5a725ea8a0fdca0a00d01a3f7a49829f5b09] (by decide +kernel)

private theorem g28 : span 4330 4358 :=
  pass #[0,0,0,0x67b52c8bfe67bc2a4b25e3ce626faf79,0x4bb842233eae115e80cb979,0,0x113b9fd6b82775e1f736ba65ebf75db0c37c76de7f825df0bcffddd87309,0,0,0xa1b095b71e68cb6400c2b8b8602993bd336419579,0x51656add1cf3592b3dca8ca1b7aeccde129e26f68faf1f45b4e8eee0c8ebf9adeb3fdf9,0xbe8f7ab443ac31511b2fa6ece5210db2e6c83b382ae0667bb25c07956c9ccc12779,0x5554d654575cac31d9,0x1a7bff1d073abb45c4d705784d199b7937be89b35667cfad4089f45b4e8eee0c8ebf9adeb3fdf9,0x9ab3e76c33d6b786198c2838db52f5a08fb0992660ff30b89c5778e02732ea55a2d6475e49423c79,0x13362e7ed4354d3baacd81579,0x37d5bf36c88a21532eb688a78a51b0ffb53d83e79f9f6980898984e79,0x23520946090630bfa9bde7bccf0dca94481b251f7cabaa64301ccffc2a422fbde4a3bbb5c7fcf42f172aa72bb2b26779,0,0,0xf1ca9a654f10a538286eab74e6556c3d6fb225aa69cfa17579,0x4628990db45d2e06745380c8541897a89c5a4779,0x301155845c3ec97586cc356779,0xcffd42270c75bdbb0739f6b6b20de379,0x2581b1ce96bad02c00316575b636d28523a30526e0f466e73539422b42b9a78c3b870ac9fd1546163ab9,0x22b634f69c5fc53dc11f852aa4a4346f138132cf5750651c3a19f0119837822a767571ca453938fc847c3e8453a7f93007e50734c46c79,0x3634dd68c063a53fb2a2974eba5751408068deac12c3d00e4d250dcaa0309,0x61b159fa9c4dd45d1c191efcd190a57c20ad12bfe8bb26779] (by decide +kernel)

private theorem g29 : span 4358 4379 :=
  pass #[0x6f08d43b667dc400b91ba2c6583f42a9f4b2be5160719859d4a13bad8c0b09,0x9654f13e81ba3aaa2d87dab146d5752dadfa38b8b15463c79,0xbf0f5d65132b8be1938be1b4cff25588a7ca047ca425b9563e7b26783d2ac42488abe1c46950e8282210532d2f1e29510e8a6de858f0075b371ae779,0xe09fe49e0a1e11966478f4b310ef9d68fca9216b4d339024e93d57b8ed4f635e6294fc5af88e4f06e7827c495e1b9cf9df1e1e6cc784cc6447b8ac8c15028b1fb959af740081c6922066fbdbe6a59309,0xe870c134e00254189dd9df8dc472a8b6766eb1fc0ab7f7fb23079eae4169dc3b8bc077432ca965c8094273df075cb3171032e4ae5b76d211c1858d8e6f578004113979,0x192280b15e6f51c1162b1a41ba9f78b74e0fd356ba31fbd2c0222f03b07362ffa0d8078e1bf3742173ac02fd89683cf97adc60442973f5b09,0x241ddc2cd0fbc007740e1f671718685c9e0e7d96109,0x84972048435f1a3e7b2b7a665e285326119d4ca9cfc70f9244c1e5075c6f10356d98a257945480e34e7f8cb8fc55a3615e70892387a06abbe5572a69f779,0x845eff65da5f89c805b3b547f4e718130dd9,0x54066f8a3f509360197566631946281e68c5999c6e5cfa0bdd33eee09bb82b3e23cd16d05ac537507709,0x249e3b32016cf99a461b0ebf1f1be70a66c4d7ffede18ee68dd366d07abd9,0x357b618d62ce71990adc6e57d68e23c1679,0x10ddd47503f535eac7a97452887829205144a48309,0x2c5c3aefbfc2ca461f2472035d9c4b7823bd4dc7dfc840cf5579,0x26ecf827f89c8a114774477b3299d303ac513381779,0x12d6d9bfdf9dd52dc1ad37c5a07014ebadd20932a310613c1c9d995ca2e15f691be64b71074fa760454dae6e38e7779,0x510c3e54c746fe73edcb316fe21881face3f703d168ecad647206a0f33a542888471ad66fe0a34ffc5d840c3984e96e0c5173c56b6fc6e3c96ba2488ae59e1dc4e6fdf313cc825f073a0b7d00587d89db09800375579,0,0x1338a36447f0d38e58856da09,0x16d2172e29c067b220e6d91542e79,0x6fa14f93340b7346e003d52e70a1c1886ecccdfdc5d7d026f6f51b1beb74ca1b9b8a72fb1dd32a11a3d29676de0b9] (by decide +kernel)

private theorem g30 : span 4379 4402 :=
  pass #[0x10bc117a2b43b7ffe0f4003e07709,0xb650e2cac86639967c0f15684d6b7b5018999eea4b2903175423ace6e5a933f93d9,0,0x100b7d7fb758113a7a8dfde1a063abfc88d59d64a1726c078edda79,0x22d60abe1f3b15f581e8bcb866b78cdc00c6cd31a93878d87309,0x273db9baab001c29ddb8ef5e80e04150466166a0b63598dff5f36e336e09adcbc851c8e02e01ad52cb62fc6addb82063eeab13783a00dd84f33c79,0x241e52358ecbadab756e115fc0806f7080dc74ea579,0x97eb7fd5e674807d9046c79,0,0x24091d48b18e914cf3ff82970dcc83da50eb75c340b16b2be1aaee6e25726f309,0x158971633ad36e4e1e24f978209788cad81c87cb75162453c6f584c92461fcda73e534782e8595fc7108caae195c3058e8d854956a2c4f4a1519444644681d245867bc1636532c7abd9,0xb66ee7e3d600fd1ec09a6f4dc06e3e451b12d2848ae4aa9998b58efdc26575e0309,0x83d421b12663ba103bcbc2a33199a97938b99c79,0,0x42d06ce8836e63dd3c02f2ddd5712146aa5cc658785d4179,0x41b1f816bded15e414810a6ed1c4ab549c04f1223d2c1077dac51ad9afe886bddc0c27207a1e88dcbc023726193f6947bdb4ae4986979c4a14a6d5149fd4281788e1841dc10c3f656618a9,0x85d07d165a5ab71b75ffb09,0x5c7608ba42ff354ba6fa56aece091716ce8f2f9d824df32eca6d1c0b9f33403dc4988968179,0x28100f77c2beafc60bae4c66521374cf1b27c257605d4a152d02a3c6d128969f4203416979,0x34dfaec27038b1385a181a75ceaa19c7f69c20cd2cca58ea6a8e398984e79,0xd72393b8aa2b2ed530447bf23777b32717dea30972d227c99c874059b146d0a4a08c23dd1bf8746b3519737b28e635b2fd755ef1758c583e644237a9cc74bdf59f9eb4f779,0xdc07c508c2e5933713f217467058b1b41f9fae581129a8088e4e4ad5a6d8b2366305ef9bb2608d940cd87046bef5e2a579,0x2623909fd17810fc01dc90143eeb31758c7a192c7cc8a7a792159328628267d56c204acc2a7f0fc813f936b53979] (by decide +kernel)

private theorem g31 : span 4402 4426 :=
  pass #[0x144e835e9fbee444ff095d4011312e02a95cd9,0xd699003265b087079f2dc77c3ed2a333d975712a0e37e3813b6fa47e4cf136fd96c3f5fed4f11914eaf9f11a716e988039d2d9de985099531709,0x1cf23e0b5c1682e6093e1d9542c8da0cea0067c405d4179,0x72379177be2544484425580e46291c9f5a7e5b09,0x86548f2b6520b4094354743e30cb74049e66e7c790b1add0c24e968a815dd0c89e4a1742f40d91874f6f508ea58de1ad7bd0ad7f0aa84d997b4d376630277aa6c896e0bd0bd017e379,0xaa296a8878d4f2686c83ec9ef127e710d19989332fd86261a991c385ab3521632f3f4d7c8b95c62303046289a0d51c55a8c94709a9d4796298cd081136a8e9a1a4bf9eff9dac951d6b21229d8233506a3506694d4d3df17dcecab9,0x35d4a1410ab820d39a9103534a95cd9,0x198eceaec0d81753f8b972aec154e8cd9c0d3c3bad3d8660d71c6c93826eb64dc2641500db09fb973038a2d986a3f5354a3ad573b51fdae3d8c4f7fceafd816978a46931e9d506579,0x4f315812a67b0bd0fe69873fff0df4e015badc1295bf1d71a4ce43c01f17d06cafa191eb34d960e551d04c72db6dd809f8389592cae1d5aa495d739,0x57952e59ef502e7ea9133c311d4f67901b4dcad86d79,0,0x16f301be433a18d463fea55addbd1bab5e4b709,0x58ec9f6b152c436655f544cc6e6fe677b88f6890f48ede181345ba612be99d323e1,0,0,0,0x4bb02226dc2dd9b681a6df8fce1,0x4bb02226dc2dd9b681a6df8fce1,0x4bb02226dc2dd9b681a6df8fce1,0x4bb02226dc2dd9b681a6df8fce1,0xaa4c4cd76f6729daa3b7853b98f5,0x4bb02226dc2dd9b681a6df8fce1,0x4bb02226dc2dd9b681a6df8fce1,0x4bb02226dc2dd9b681a6df8fce1] (by decide +kernel)

private theorem g32 : span 4426 4465 :=
  pass #[0x4bb02226dc2dd9b681a6df8fce1,0x4bb02226dc2dd9b681a6df8fce1,0x4bb02226dc2dd9b681a6df8fce1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x452c3c96817dcf24c0a753c80cfd9efe075ac92bd0f7bc7cf9c859c8f7c6ec7216aeac47cc266d0ba1705a040f8eaf269f1d550d8551e462b2a58a2d96dbce1789c562e7493ecca49452309,0x12c20b56032d4fea231e803490416c7e2eff1ba3a3e27d7571ae56d293d7954428f8ae614b4fb07e028731d636fc3353a160616976c1e387d9041c700d4852e594799bf13711364c23d71d3d1b96dfaa2ae0d6e6e4eb469afc2bba36e754e448fb6679,0x452c3c96817dcf24c0a753c80cfd9efe075ac92bd0f7bc7cf9c859c8f7c6ec7216aeac47cc266d0ba1705a040f8eaf269f1d550d8551e462b2a58a2d96dbce1789c562e7493ecca49452309,0x452c3c96817dcf24c0a753c80cfd9efe075ac92bd0f7bc7cf9c859c8f7c6ec7216aeac47cc266d0ba1705a040f8eaf269f1d550d8551e462b2a58a2d96dbce1789c562e7493ecca49452309,0x452c3c96817dcf24c0a753c80cfd9efe075ac92bd0f7bc7cf9c859c8f7c6ec7216aeac47cc266d0ba1705a040f8eaf269f1d550d8551e462b2a58a2d96dbce1789c562e7493ecca49452309,0x452c3c96817dcf24c0a753c80cfd9efe075ac92bd0f7bc7cf9c859c8f7c6ec7216aeac47cc266d0ba1705a040f8eaf269f1d550d8551e462b2a58a2d96dbce1789c562e7493ecca49452309,0x9bf8f25c01e7ea7d4e4b083cfad86d79,0x9bf8f25c01e7ea7d4e4b083d0c5d7c79,0x62988aee5196a86ad04226f3d1a63c87abd9,0xd95e3c93468613eb625e314c9c543d1a63c87abd9,0x37b2867b6c2e663b1a55e1d94495728d5d3e96acc6094272a834e600a9,0x7f7b79e435abf2b907a391a8a1f563350907c04bd21,37,0,0,0,0x3b49f853237396c05ba45b5,0x627f71d1f2fdbc0fcb6732d4d1c8768af597fabd9,0x1524e3c9a05edbbf3132dd885271f714112fb30c974b132f463f1326ce043036b18fe50ffa6f4725d3f643f349e421235d2b4829b619ea3299] (by decide +kernel)

private theorem g33 : span 4465 4506 :=
  pass #[0x15a26b05a82dab0a7e76ce91ec6e80cb8be1d69450599326bed63514fad09,0x15a26b05a82dab0a7e76ce91ec6e80cb8be1d69450599326bed63514fad09,0x15a26b05a82dab0a7e76ce91ec6e80cb8be1d69450599326bed63514fad09,0x15a26b05a82dab0a7e76ce91ec6e80cb8be1d69450599326bed63514fad09,0x15a26b05a82dab0a7e76ce91ec6e80cb8be1d69450599326bed63514fad09,0x15a26b05a82dab0a7e76ce91ec6e80cb8be1d69450599326bed63514fad09,0,0x38cc9934b66a3daf3a11c849abf792c5b8a825b4986ce6b0e542f44864d279,0x38cc9934b66a3daf3a11c849abf792c5b8a825b4986ce6b0e542f44864d279,0x38cc9934b66a3daf3a11c849abf792c5b8a825b4986ce6b0e542f44864d279,0,0xedc3cf24336dbf4e9cba7731d849a5b65920998084f195f694868e7435bfce1,0xedc3cf24336dbf4e9cba7731d849a5b65920998084f195f694868e7435bfce1,0,0,0,0,0,0,0x3b4a38002598d647128b09,0x52a37a1620c9876e45436939c59f709,0,0,0,0,0,0,0,0,0,0,0,0,0x34f266a5acb03b1b31fc06677c42f59b162b83d83b7c4779,0,0x23940888a33a6c15c7b29956ab781e4f51224dbd42fc4779,0xf84934ef4d62afb0157ea58aa85b0ff53583ac5881136ba7347591756a35710e79,0x52812ff131d6def74070997436bb03c21df76d24cdb050772ed2024e136ba7347591756a35710e79,0x2913bdedb188240d2ac596010bd6a966cb6d372c498533c27ac723cf9ea7f910a2f481ec8a6232d3aea1742ba77e43fbf661d8d4a0e3704b1c6c95acde07da7c7ced2024e136ba7347591756a35710e79,0x52812ff131d6def74070997436bb03c21df76d24cdb050772ed2024e136ba7347591756a35710e79,0x19b8ec4a785f6b5b6cd633219e6a3d3d6c30c746d0bf309] (by decide +kernel)

private theorem g34 : span 4506 4531 :=
  pass #[0,0,0,0xce5e7fe9b7eaede4dd3935091bd136e446b3467fcc426d2779,0x489162ac2bf6fcfee58473d35e208fd8058fcd82cda4bceba6222bf7d4dee9d301d20c23c79,0,0,0,0x2f2449c71bc498cf2bae2752bdfc03c62550e55cb8b3d25152e841666a550c20d892cee82c140c56194088044ee7a94dcb53c864f6cf9de91a32ed46d79,0x220056c2a59df226b2a70adae4950df1af28ba623eabc6168179,0x67c13b37f4114857320fed9,0x1ddbb8ccff09f10cb94650b87c21f4820567446ea3ed063e2790a5288f103171510d94a9a260a2395711f6b556413309,0x8bdda7cc38c54b50950c2316e5aaf24b38e22e769f38272b269c4731180887fb01acd1b64d1b09579,0,0x84b3e8284356f8f1701852d1f09fa22600e1,0x84b3e8284356f8f1701852d1f09fa22600e1,0x84b3e8284356f8f1701852d1f09fa22600e1,0,0x2875b9d3b21d376aa040549b8950b907d06725df3220a500935360dc53b056faa5e7459250363a18b4892178a6cd0455e9356b9f36f5fece6b6eaaada184680daacac0c96f330913e6e707c30926c0b09,0x2875b9d3b21d376aa040549b8950b907d06725df3220a500935360dc53b056faa5e7459250363a18b4892178a6cd0455e9356b9f36f5fece6b6eaaada184680daacac0c96f330913e6e707c30926c0b09,0x2875b9d3b21d376aa040549b8950b907d06725df3220a500935360dc53b056faa5e7459250363a18b4892178a6cd0455e9356b9f36f5fece6b6eaaada184680daacac0c96f330913e6e707c30926c0b09,0x2875b9d3b21d376aa040549b8950b907d06725df3220a500935360dc53b056faa5e7459250363a18b4892178a6cd0455e9356b9f36f5fece6b6eaaada184680daacac0c96f330913e6e707c30926c0b09,0x2875b9d3b21d376aa040549b8950b907d06725df3220a500935360dc53b056faa5e7459250363a18b4892178a6cd0455e9356b9f36f5fece6b6eaaada184680daacac0c96f330913e6e707c30926c0b09,0x2875b9d3b21d376aa040549b8950b907d06725df3220a500935360dc53b056faa5e7459250363a18b4892178a6cd0455e9356b9f36f5fece6b6eaaada184680daacac0c96f330913e6e707c30926c0b09,0x2875b9d3b21d376aa040549b8950b907d06725df3220a500935360dc53b056faa5e7459250363a18b4892178a6cd0455e9356b9f36f5fece6b6eaaada184680daacac0c96f330913e6e707c30926c0b09] (by decide +kernel)

private theorem g35 : span 4531 4555 :=
  pass #[0x2875b9d3b21d376aa040549b8950b907d06725df3220a500935360dc53b056faa5e7459250363a18b4892178a6cd0455e9356b9f36f5fece6b6eaaada184680daacac0c96f330913e6e707c30926c0b09,0x2875b9d3b21d376aa040549b8950b907d06725df3220a500935360dc53b056faa5e7459250363a18b4892178a6cd0455e9356b9f36f5fece6b6eaaada184680daacac0c96f330913e6e707c30926c0b09,0x2875b9d3b21d376aa040549b8950b907d06725df3220a500935360dc53b056faa5e7459250363a18b4892178a6cd0455e9356b9f36f5fece6b6eaaada184680daacac0c96f330913e6e707c30926c0b09,0x2875b9d3b21d376aa040549b8950b907d06725df3220a500935360dc53b056faa5e7459250363a18b4892178a6cd0455e9356b9f36f5fece6b6eaaada184680daacac0c96f330913e6e707c30926c0b09,0x2875b9d3b21d376aa040549b8950b907d06725df3220a500935360dc53b056faa5e7459250363a18b4892178a6cd0455e9356b9f36f5fece6b6eaaada184680daacac0c96f330913e6e707c30926c0b09,0x8e5add98e315286220a81d1109fa0e2b5c3b0892a3e20c1ddc6ff960bb31e62d583b40c977f50b0b9,0,0x55ab51c74edf47feacf90a63d7a1b71fa7b69c79,0,0x1ce23da57a1ea45b5,0x281d40526cd0153905f2de3f657787baf011425af8fd45bda73c4a9ce5efe93634bfe8d6b5,0,0,0x57bd29a9db7961576d989315af7b6db0871475a6a3a62a27197d974073e070d5b64d50487d6dc5ba386fb5,0,0,0,0x14d3cc1f70c3c49a250fdcef74bd67679bfdac19ac569505265b4ae9fab5fa2648455e760d8aef5579,0x117d641e268a9,0x1d786dd573a25e0b9,0x149b8d0ae7e44d33e6a3eb0bc0394ef3b0a6f795da0e490a579,0x3b14deb641315e529835f6e7702b4a8f22aed96c978ebdc918ab53eea189993ed0ac3c3112adc7fc521ba2146e3e14cafd5f0d53087a6dc4a724f4fd65aa70c4a8bf13015a70ff4220a25306fab10d6f52318f6a43f97979,0x278413433a8299740610577c9f99b720309,0x258ea5a2388ebc3049d97e71141635d73c2dbd3ee9c1bb7698c4dd42e82ee7817d5504f5bfc0309] (by decide +kernel)

private theorem g36 : span 4555 4578 :=
  pass #[0x1ad0839421ed9a14682aba8996ae65f709,0x3039aee574585f0607d6134380805c532f7eec0309,0x97fa392f996dac5477d2d79,0x474e1e5663ebec137065674d8bd39b3fdf9,0x16958c14b1ae20e5e411897fa701c231f83c8e7faa7315bd663ca5d81a4e600a9,0x76b4c222de506ba6eb1929b3fdf9,0x67bee86dcc1de49d335eec23613c1209,0x1d3f9c905b83209572f3931132845fabd9,0xa0d1ffa225ff7941a88fc8867a6bb04ab100c8792f548514b60d90c4a6f169445d50f6f0d5d499fd4497de9536ca9bc39f0ac11c350379a34309,0x822aaa4e202578e47291717565383b2313e68bc8236dd2779,0x8d1e6437908265b0b1d0ba852a0e2483d1c76fd93c3975270f52993e8aea2e95aa489f00c83f6057bd354b055d86836908bcd5e8e74f98d4ffc99bf4b60ca65f81cb9,0xa5728a6a639,0x3149f00484fb8975fa27bfbb088cd113979,0x3a18dd57cdf727ff706bb1e5627af96d2dfb200d625313b80dbb2e58ecf5bb2c39c6563cf78af8c779,0x32ac32ed894908804b4b56de9c18eb4d883a3a9037e32f4d1c0b90013a7e40115c3c211f4bc341331eac5907cf37224b9f3ed4b1d7e46be235234ee9,0xb62dc1d9b79bf7fc2795591aa34dcfb364305bce0414d4e46d70ed54c1d9cb110296aaf54afbb9e5d4779,0,0xe125be14a9adf7b4379b35fd8d688e70b98c1c09beded56c79,0,0xc01ddf1b5b0ef0e53ae52e96a9d08c064892b8f5d7c79,0,0x1059c7f19bf6a3242534d570a2e8840a8593f22478ca956a3ae362010a86ffd17cae7b06bbb117071bff30d843832c7156574106ac818e59d4779,0x3d722c19613145e7465fcb15f757fb369e234309] (by decide +kernel)

private theorem g37 : span 4578 4598 :=
  pass #[0x7e76e8a7e63d19b9cc98e48b546f40cf6f1c7514fad09,0x25c4c8e0f176ad29d9b562d37e7fd21,0x34953f2181484a0aaa5d349269a43f653ccde16b1ceeb6c47a28b337ceff74a96ec904e2acebcd1a8259,0x10ddd441337fa620f6bea191239e74437b00ebfb09,0x1afc64158e4457b8c4779,0x5af5d183b9343c368aeb7dbb44b7bb721bef2f4d173b0c9431fa96bf10090cc2fa7f2b202103966e2e61,0xa9e362563aebf5c2f2217d5254e1cdc683e52144f4025f6afdd0031a4cc5010d479041266a6a5108b3033554fb5e2abafa86d3c3f7376e7badc2e52908eca7fb09,0x6b767d8249d265cc8ae966196ffb1948cc863a63620731f09,0xd33dae36ca9b2ac39973dccddb891858b07216bfa38c69c8fe59ce1,0x14ed03b1969510007e0bcaad9c309,0x5f9ef3172d8408234d4f4f5f5d09,0x225f66ca55d0c7d25109247f66af126e6aa0309,0xb39d755e8ee8aca059bf66faa4a0f9bcabf47c1be0800699dbb9aa13779,0x2ff27eb67171d4d47d056cb863e379,0x45798363cb081213dd7b1967d580f5a56d71c075ad07d7377cffabcae5d3b9f309,0xcffd3ce61374f5e1ea3c49157eca1779,0xb48199d00d71a44b6c20deb1f12a02349c79,0xe96d8b01e137fbd9dfd53f1437f8f0709,0x5114d6dd8ea3951300ea67a13af598e5d3ca8ca126e3dc0dc8bb76b95fa02a0309,0x163575f65e30f979789c793104c0cf6f1c7514fad09] (by decide +kernel)

private theorem g38 : span 4598 4619 :=
  pass #[0x463118ea84fd8794843dca188936f1c7514fad09,0x1ec5503702607bea89a7e6cf91f779,0x4cf33b6af1ba834a0b9e16ecf91f779,0x1a0a3df1ed6b6bbca7f58566a5676d89853979,0x81c3f7cc9e19b9d4ee042e0ac79,0x1c9db891477ce631ff080b51171a0c642cd683cb2a0b206cb1fb0def00fe6f578004113979,0x1c9db891477ce631ff080b51171a0c642cd683cb2a0b206cb1fb0def00fe6f578004113979,0x643ee459eed5d030f27376c1a83bf47ae76a43fa7bb56ec0fda88d5a41011930bff52ac1617f3be937e9d8f698a37d0bb435ea3e72c7abd9,0x6afd45b2096a72b81fb944202801c44b99eeb434fec038075acb2df663639578c139f9922ac1617f3be937e9d8f698a37d0bb435ea3e72c7abd9,0x24966fb348fba84b57b03676c5b52fba6eb57d4aa0ca5aaa6d9c05c29e6909f3ebd81f00fe6f578004113979,0x24966fb348fba84b57b03676c5b52fba6eb57d4aa0ca5aaa6d9c05c29e6909f3ebd81f00fe6f578004113979,0xbffee22c91bd31c8779,0x3e87bec14a2b4b309e45f88309,0x11dc0682a2b61d6d90f8b5649f503c0151999efabb5ff198309,0x16d5caefbcaba619a744c7df49c79,0x21dce39e8684ee6545534fa1bf3eadada9a06ab85da14214182a0309,0xc4c948f1c33c4c5051ba49392e450797dbd7ad8e6eb840705ab10104a1e0309,0,0x9c51c4a4e4f6656221ec03e255b80298507f2500cf16fa76d788de9a33bd4b99c79,0x8a0f6e25574a920d58b4ac2cda09ebe2d7cd4fb09,0x55aaf1f289047ef5f5c9e6bf351d94a3894fad09] (by decide +kernel)

private theorem g39 : span 4619 4643 :=
  pass #[0xc289a0eb668cc7ed3e2b2e0817a1,309053269,0x43d242662e7c9aaceef49e5ea049c79,0,0,0,0x15eee284b076d0ec0ea6a54fa1ca7b24edd98d8a984aeef7437e630bf309,0x1ae32a9078639aa47a4d3235a88833c2f79,0x15644ca3a1cc1e46530ed76765b238cabd9,0x65fd39e86f4e358523e70a8f84f01235a5ef642cefde79c2ad971d8388b461a505bf309,0x1be0c8bf6beaeac602dc19c7462eeb4170097d5196b04d85687837cd174e32cdfe764b78e40266805aa0ce1,0x231c008a592b7da56bd5a5e6543d1a63c87abd9,0x758c6235b58377af1797c2696d8d9fa54713332ea8d9d693acc2c25e748b31c539341cdf3dea06b463292cb7591a5adc2b62c3d862dcc021a05ec346549a6b9,0x3f838e104605573612fab2b10a99f48257d6ac18a1d9a6a0e32de42cff68feeef39,0x2a5cf7c683bb1b512a35ed7ef754f6746a9f35cb38a6ee52b4708da0c5916846116c73e6be6be3c5cc690925a954fb8a58c2cfd70ec32ec521,0x1fc97ace733202086be3435b4ef2cc446cc14c70cae01f540cb267935a17cc6e6bba9cbf0d4d5fdb10e6995b321acf34e6be6be3c5cc690925a954fb8a58c2cfd70ec32ec521,0xbb5dc718abcc9fbe7ab9,0x1f388d668611ff065c1e6a97350334ca9ca5ae55b6bb2cee20813941f35a79c135099fd0223366b9,0,0x15787779f75a11ea5dbd84453f23b09e5e1f4123bef80a0db24d79820c2cf84fd7cc74f9bf89bb22fa752802d229a136bf292dcc021a05ec346549a6b9,0x3005c35f3390460346f7717badcbe290cc3e8bdf86be880742f2b027695bfce1,0x135a90dde62f96bd9dc51f2a7d65336207bafbe7b2ea0464f6e0491fe186d25b8860fa752802d229a136bf292dcc021a05ec346549a6b9,0x546af163a3d56d9a2ff08c13eb5,0x366f5b162aa2121b3b178935d72391351992af86b772749dde0885453a4eec3ad6669fa752802d229a136bf292dcc021a05ec346549a6b9] (by decide +kernel)

private theorem g40 : span 4643 4667 :=
  pass #[0,0,0x17b1194a60d3df70946abfd277bbb8a55d74d9,0x29524e778023416f883b6f1c7514fad09,0x3ad49fee8c8b28061af98113908a55d74d9,0x3d8f20e03ddc0daa73f9f0ed381e699eb30b0eeb8a15a23a9ba0d726a148e5bf476954b04121,0x5a267c2139ba72cd595bca9cb45f309,0x10a36656ac58b63f6da6ba64d1c0203d21,0x160ccf7b5434e47f9b095496aa661ab44b648e94ab1c084173763c35a4cfa0fbbf14b4ddb74cad8041546163ab9,0,0x19ee340fb049a9ea6c0becfe12b77ad9a6f2663b0fe377e10117fdac1fc38c49ea0223366b9,0xacf93244f0b1f84357c266fdd87c520096a90d6e702cca891706ee84b8c14bb73815fb98ac0c2dbeb5c98e61a5a39270a1b4b8be646174d26ccb2326379,0x2b3637c43782610b0032224da5b17318e93a8fac9467925d306a26bf75e5ed170e60a3fd7ad4dc3be9944153dd9168309,0x1dddd2c389fbdf30a1918ab7ac14576bd4a18c0bc34fbf4d0f44aef3cb8e9857c9e015e6c6c17fdf0f3c51a5c890f8458cd49b557f239d81f00fe6f578004113979,0xbe7fba71e936569f08576f2281aa0309,0x15af2add84f68e8e0f7ee870fd993e70d52b2147b09,0x10268c371b91cdb514fad09,0xe395cdb243bf5a4f3c609b205153b8a9e370ac2afc7e58f7a7421339ef68106bdc3d9e283124e4cc994ad653dc06d5671234c1ab11e779,0x4787754fca065bf0daeb93a5f9667acaaca606b4e48dfe54a6bd7d6ee4b5d94d1806d3135f9d81f00fe6f578004113979,0xf29807ebfa6a33aa6253fc690f136379,0x3e59f44a17dac1eba8fb1b1ec9c4a3bae4585deafdc48309,0,0x66c832173f79,0x1d479b19269c5f017e355] (by decide +kernel)

private theorem g41 : span 4667 4687 :=
  pass #[0x71c5a0105a5bdee9a4e26b0e1f98aa5e5bcd009e779,0x25a11bacf7189f8ab3e12ef3f4d009,0x154430a2e0e2edae9623301336c53aab111a2629ac48186484d883a9da80145ba6e46e7c8a044d1a941d93fea82bf309,0x45d2113b739308e1,0x177300312d844c3b643e83d009,0x17c50eeee85ae51b6dc83c70a7d957e379,0x294f545bf701884c231cda2ddacf8e02490e02a0a004e3835d1681f0bafeec934b86e2ef56e5dbdd080dff97044985fa929eb08e9dd3c7088529b75bf973e61c5709,0xa0612917342fdc362da5006d64481a2c2017ade26a410efa517979,0x1ab8c818c0f568cf02898a32b166fa4fb7b363fcce539ed054e1e3935b1424cd014aae523200818f309,0x22ea83971408be4092d6e0ed3aa1e8a3716e72dce0cc3afd59dfefa86cb1ee8d376f042ad217b55618aae2213e88a134101c4d19a762a34059283b786ac976b4e845e8736d21,0x54fb0b574d38ce6a4aee3fb371c09679,0x33065c5de2e99e62a38c42f7a8cc80b8d6b9eb1aa0712f54a53e84779,0x444eb20deece2d6e31ebc1465e779,0x18feaf62692ef7e97177fff0e7778324a1cf1c7abd9,0xe42e5e45d16580dacfbe8586b790f0839,0xb3b5da6a0107779,0x11cb50593520e6ef29e80a9b12869118ee5eb5ef4e600a9,0x363978f79c6affc847ec6588e4b3a6af53690eaac18af6a236c6fcc17fc4f2c803d042f794d7dda348c5d6aaea8c436aba854967a263c783ec2a94f83d09,0x981d5260de6b8233b82f24a1cf1c7abd9,0x3fde38b18f646edf5877c7197cdd6fc97aecbe49a4ba0138b76b41be94ea28637e80f68b736df92f2a1186429c40d6a1e9664de19d94eeeb7ff9cdc79e5eb5ef4e600a9] (by decide +kernel)

private theorem g42 : span 4687 4708 :=
  pass #[0x76941ca4497fcac9a750709,0x4f8ccc999d58743d5fe75db9e307d001da200452cae6e7c0e293ab21401fd2435db15689f8a1df8a8de7bc021e2305399710da7c7f06b7684d093b37e6b9,0,0xe96d8b01daf7fab8e22c8a62b9019e509,0x1013f7002bca35a1e3cc349b4c62251bf99aa34a4db9d30136d6fcca528a64bb47b09,0x124f3c039295ab1a159cb16ed42c7a4e6e7042b31d84591c08b052589f9b5e50c6d21,0x7bc3478256c87e4c31bc96c6614a5be25a2db459c16810bed60428c81d1e81d815e5eb5ef4e600a9,0xe96d8b01daf7fab8e22c8a62b9019e509,0x19038f51d8a301d7edc7d2d79,0x474e1e5611db062122f9a7081af8bd99c79,0x36604e6e121a47b728d8a661a614653136f1c9b2bdbf9508a3fb8c12b9c024a764d66561b8e1581511e5c7a08a380f4ccd1e822d21,0x7329317044518532be5a3a852ed3306a053d5d8fdaf96b351791bc6fda94f6e42ab57446530b8a25924335e3be197a5890ec309,0x8893aa06497915e80890f6e6771c695da12043b733f68a7e71276244c22cd3dbb7f7c6fc80c56194088044ee7a94dcb53c864f6cf9de91a32ed46d79,0x13c72461f9aa335ed95e0320663faf8ba623eabc6168179,0x99dbc08ecbf431680cd8f63a2c821ac4dfa679f23e0b7d8d21,0x6d906018781dfabb71a96450740b6c284b09,0x9bf810288f7173b3265d1fb72b2ac87cdd528b142f915d459ad1a34309,0x2ca69dbe356cd4dd19aa4efacb4cfc4f96de466dff6da22ec6a9d53b673e2efa937f13b7fd67739f8186ac99ff8da73cb27cc74fa305709af3ec12bb765708b3ae1e0309,0xb6c81031c8f648f69084868a6a8c75cb9b82435144adf6342b1fbb782168179,0x34b3d22bae3dbd6c20fed9,0x3523835f0cdbb1edfebc2ca01c168b739009] (by decide +kernel)

private theorem g43 : span 4708 4729 :=
  pass #[0x238e0267bb0a09397228262a2e02032fa4e901352bf79009,0x1e1d0840908651c0a3f751635cbdacc1a15eed218e04adf6342b1fbb782168179,0xa099e406f7c67e57ec303364feff12b2e949969fd710bd53a5921cd0bf56d21,0x224c05bcca79d95915c32684d0fa83d3835bab14274810ae94ba895d2b9ff55cfdf5cd559fccb0f8f7a739f5f309,0,0x61f66d300fd09951c4085fbee1331f98e63dde657daace493c54fff5d29903fab4a86a65b071755d9,0x1b9a759fabb7526c6e9cf15c7d006b27371b94bccade94e698994fca4ea598309,0x6253f292950ba9e7a792d849aba1b4073f67a0e513639,0x38d4a5ae87f676072bc4725b2f31d8e772edb1758818148073f67a0e513639,0x596f7a6a3c7342479076791ca748a1c2486505b31ec0807c38c2635017e379,0x6253f292950ba9e7a792d849aba1b4073f67a0e513639,0x29b86723274e32679f3709,0x543b36136f0916c475686f320360beb3fdf9,0x2626e55bc9392177fd0eae79ad8cd7d0c19638b24c9ad7195473653304c6da963a61682009,0x61f66d300fd09951c4085fbee1331f98e63dde657daace493c54fff5d29903fab4a86a65b071755d9,0x1346d98b002dbf3b02c440aabae4d61e7e16328524fe1e9f55c66aa84121,0xf5e86eef538a845f323192bd9,0x167e7be97a7a15ad45ad4542c2af39b1871064dc2f3a01c6c9a6bd21,0x21a9c1a90991601e5a8259,0x5e6ac0776bf01fe5f28129ed4b73b103aa104d5e07ae74971bb175b9e7f6a2f5f0c738c79335a2ceb48221e21afb5,0x167e191632749c697afc8bdbda3ed08b6ad8ffc9701e83febc596a9d42c148cef27a801a4a05ba386fb5] (by decide +kernel)

private theorem g44 : span 4729 4751 :=
  pass #[0x55a468629de11826df320bd21,0x1a460856d58f2628c9a40b50067d7b4cb17e41b40d3699f709,0xc9d88dc67bd7db6f6036c1a8ac37892c75b7bcbc6f0d714fc89,0,0x141ff062d8b2a5b2d883e64506f779,0x9c9e6b637d54dacbacebd2430ebbd7b3e28055c848f71dc3c2cc8e05a653367d50487d6dc5ba386fb5,0x67b52c8b9960204fa54b26402fa38e79,0x6db13cc3b768c63dcea4af99a197ddc0cbea3229af54e2e720931b6e338249cfc419b8d7912a4751371f07da535703dd4d68add75eb3a5b4b9c37687c2ece8020d5509ca71f9e89e68dea304ecdf67c76b1b86cab50b0071b1bf50020fe88d068a7d9e3c93da0309,0x114b07fc32f6544a67f52b731cc26705ff42116329b02017d385225c7cc19f7fad199f5d303a820ae4f249c73fb3277d7af8823382693108a69ea2fce6ce24016c1b864d4f7b4a25f709,0x3b67329cb5d135b4de6402fa38e79,0x205d01da955e6990a246d1d28d8a023f17c79,0xceebb2ba1a36fd08c360454701c38dc565b850276ede6252180b2e25579,0x71feef11d878a5faa92a13e79c29d5b2850b8e3c9e63d207ed17e11e0b5e5dca26c5ac5f808bfbb36bedd568a52c7709,0x4d82d56055fee94320cdacbd68fbea085889587cb9337988a0a410a37bb37615fea87c3dd206bb2da43cd70cf268a94420b488f7361bc1c5e09,0x11084a5ae3929af1948f4726402fa38e79,0,0x1b44aa63400e9726a96bed1811a5f07514fad09,0x6a281036b217ad36697abd9,0x1f37619353534bc5f5b75b19a77b1e5bb416eb864465cb8fc21ef766abed8758e37f952de4ef751dd49cc32d5ad5294773180504e0775c03409,0x1db411be727e78cda4ef83631e8c65b73b41cbac540c14fc022efc493b6aebc04bfdaa531ce04dfd7516d0e006a6dd0768ea1,0x1bd74a6462e4ccf56c4ce45749c65dd855233f41d90553baf9ee61d0615c078a9bc04bfdaa531ce04dfd7516d0e006a6dd0768ea1,0x14256045e61670e4438da0ed28b2c2d2b4e4d278876717a7e99bbbe8ddb39d8634335] (by decide +kernel)

private theorem g45 : span 4751 4768 :=
  pass #[0x2e0c4ff83927106c58b874fe0a5acefbc9a8fa82850ab1b0de6c309,0xc3db2db4ce36f13763c7f80b734bce03014472eadc6696f0343de03eca5ca5f67c38ff838114ed152f1d537204145c164fad3f5513545e66cbdd7ca3a9f2ec7dc22ae6c268ce5cb3186af8215fc0664df3f00ea391a4738ee9,0xcda527315e4f5a7589f26ff262c43389e327932ad03fa3757bf6b98179,0x1911412760170865986bc968b3304a883502237db0c8c2bbbd0ca3308345823852be658da88309,0x1911412760170865986bc968b3304a883502237db0c8c2bbbd0ca3308345823852be658da88309,0x929b944bcbd170ce815aac5dce49090e34e8f9cf9bfef8a3689c14ea05a662cc44779ce050cf7cdf7f039047205947ad164e311f7d2c82ea44993f5fbb991b3e6adc6779,0x47bcf826fb616750441677d62745b19fbc670d86db638ed9e42901c30b08c84e4a966b23972eb429befa7bbfc5f75def70aa6660b31bc6fbd142a61,0x47bcf826fb616750441677d62745b19fbc670d86db638ed9e42901c30b08c84e4a966b23972eb429befa7bbfc5f75def70aa6660b31bc6fbd142a61,0x8f1c01d12b9a2efb2140aaa06379,0x38763ba102acdc386684ad379e856cb8d81800b060c0bd0afa99ce568208be4361,0x143166c5839ad7fa48cde7aa464fa01c1479053011333251c09d11219265896d950e7587df4a22d5b2748d91a5e141e501c8a75a27d93af48c167258cf41806ce571e9fbdd3d5710a395d5b822d21,0x6e1a2d72b710c8d66f73eed6bb586939220973ed889033e2036d53719a09579ac2400e3cec738ab13f0b6c0013ff97c79,0x3918e7a45e6e78f268cf125330ade9c0dd9be556047b2ce600a9,0x5bb96bb076e39947aabde5c4370ead8b12a8e8507db0c45ee84a88a88058b63457efcca015ddc40ae9d1fc99353446d79,0x1b2933a48a022ded414c1c05fd2ee738040f1e03fad34f069230e6a34126161ad062fe9105f309,0x4359d28894b4e1223a74966d45,0xd4cc6a8947d224d824061371d8dab89bb847e5c70f873ee61e56fd37c66e67441ed9444d2767dbdf12d34e5684a28fe77f59ed90a09e80032e87bdc861d94ad882f2124128b581a75910bfe0709910a00482c8cd404fa9f989f779] (by decide +kernel)

private theorem g46 : span 4768 4785 :=
  pass #[0x246b68e829d3505c069f565cd665c4afd2890b9915e75e474f6130dfba852f75f3771c6e345c7a794f16bad615ebf3c0b6677d6e3a6f064e87bdc861d94ad882f2124128b581a75910bfe0709910a00482c8cd404fa9f989f779,0x19b6a32301e798fd946cbd8faff5ea5ec7f97c6c8745579,0xc91aa5d60b6f7877d8aa68ca95c947f20c216c2ed7153b2fb258b5c032790f75236379,0x26fa25dfd9cb7764325183c5576a068f0e771541db5928fdb773bac1ebca9249be4020052b6e46cc1bde1ef492b5b587e70eb5,0x21dce4895bebc8b64ed7e3b8dc004da9b8b89b6bdcd9bd8f15513639,0x2ae7b68fc5b4c65f897925663a6458cd98aa8abeb98abeb90f157709,0x176bc430d2eef87ba81f7f36151555f99df52d73e793eeb2129170dbe8fe8e49d681176055c64eacd090b2b21ce0240326c2e779,0xcb6f2afe6a14b1051e4d0e21ce7714c4e347939127117bdfad5839,0xc50fa84a5a796f79fca4ca93bfbba60b422d9f7a5f309,0x22067d7e091d1aee20fba33dc2c8a71ede53717b7e43698c3fbd09e7dd5f509e8ad713e64bcadb56d1f036d3a980d45b65e69f722e55d829dc561d78fe9806923ca00f62c67a1d30d06ebfb09,0x77945d8a8be770ad1f4a90414803952e6a3e0419337cbab1a3e8a0faef486e26a6f86ffee57b08cd3d573de8a6a56526f61bc5163fa3f138af034f4230f850905969fa8fae77c06c6490c5dffa4a379,0x7737e96ed0e4d25665efca73bc646b8b11cb567d8d17e5e058b211f295eaa378a74f7c71c093d24a3c7ef7b2be41ebed9,0x5cd1ebcd68aa4e94bc5e99438823a47d1a14ab346826666b7d2c4ca9bfb28b77a9cbf39d4026c309,0x40a1edcea172d64a21bda919f34fe035ca57340ac5b76457fd8cafe630a8d2ddd3cafb43f04f51b810b1219852c5bd927362da7f6dbd6063fd9049322b03290953b91a4f9c4a777a9fcc13f0e1e5368728959d075f17fb7eac1536ef2d0b09,0x3f2bf4aefb1eb6fed14ec58329a9a0d59ee6c20d9,0x1f2b5dfbed2efc5694c60b3f1ce17cf2780b10ccd0a92d847bd8ec0087610ee3cb3b324e1c5dd874030410ed607d3ca18dec149c7a9bc4151bfbb8b45c3e08d229aa01044a22e27539911d69d56ae0c7b17900bda781e80b67c26eac44bf5,0x54b77a4ef33895c8d9d24baeac44bf5] (by decide +kernel)

private theorem g47 : span 4785 4805 :=
  pass #[0x1459b828379242b4410890a2ac6dc46d2e47e39bf740762736c833ab871db1b880d22c865745d43c409e0344bf5,0x5c7030930607b0d4f4c293200344bf5,0x1143bde7b579bfc9e1dd11d91d789949d5eb94659f7dbd5a7b50c65ffd7eff42ce37e5d869205da64470471167005149e9a9197c5f309,0x500ad2d1eb5ba764aa09af60659b86b78bb8a78883d319579,0xd632d52c92daf9f4be4bce6ab4fabb86bb31cfb33c2353df4265cb9c991cd988aa2e5a96c345599426e314412a5fe84425629dcef5a8c2f6f592e58042ea8fe073009c234d38b8fa5f78f3289a933c79,0xac21cd4aad7151e94a208d07d0c7075f86d10c6410ace55d7c74f9,0x6a973c3ea398decc7185481b9eb9dced32c8b02c295943fb5a5dc262ddf02f05f1969dde67fcd1729236d4a6d5825b25b8f7ca3f9e53a35f06748b71d24b84c65d163a56dd39611088ea2403a138efa06d1cf695b1d3f792b9580909285c5fa4ff57ab6cf6bb25a5cf616e779,0x41d8af3643d760205965f8f66204bfd02ad29977a11cd2fd7d868c6a646da91252a13c5b4154e7b6760f097c366e3b3f54b21ebc5128090ef1d62cc5c6d3300da1cab61e717131013978223a22ba789db79981e73539f4c2f39f635f361f0a0c4991163c280fbad0c5a0d5cceb0705b202da0a91a34309,0,0x7fbac1a146b0cfc56b5,0x44fc79d35219fc7ff969670f0bb80a19,0x1fb943f79e2bfe2ddcd501d30985447d5ec3543caf13f46f91396b5ab2521,0x16a12d68c05b939229a6a422d9d4f466a21709eacfa1fff00e39e3677e57b22eb9e3f2ca29aa4e31d37520ced73548553708ff73692c56d661d8d7506826fcfb5f2e67acf20ac309,0xbe25523a07f67c9c9a51f8c2b3707abd9,0x2b7f94216368e38119c892205bf36657d19930ac062002e8cf3b0036e1836d09,0x4b434328d11074fc69cc24aa04a9e64274807124d999a09,0x4b434328d11074fc69cc24aa04a9e64274807124d999a09,0x17be93b92b2439546e4b337a1427ee978cfbf9adeb3fdf9,0x10a0ef6eddbfb6fd774a7fbf677da54f1b352828cc9,0x5076b6731918de6ca8df12208a6bafcabb36bcd16c7a135f0df2c103dd4467650c4b30e844890609711947bf0bb179f779] (by decide +kernel)

private theorem g48 : span 4805 4822 :=
  pass #[0x6277334ff95ff8c29f9bfda32fe4e71f6dcc90f09,0x121f9e3cb834db63f773bd5995aa049fd3937e26efa7a072e06b1eba27f09674d40d97ab25ed12e69085bf1799992cfcc83ad7c28fab3576144bc42dc9c316f22e40c626418ebc6513979,0xf180a130d91f7eea63d37e0729ed911451b7fd97ad8592f4d719f351efffdf4f9b0d319d4306454bed1785cfd76b3cf8658366f795601e792806ae8b7ae57a401b83b71633700451a9217b79,0x38e8962ac33110c61eab58c2d212d555a7ac3b32caa91b4826ed3fa139,0x1862d13a3b84055727de67836cf484906509304a603e1016423420bf39ae0beb959a6b09,0x39af97c22969e7c50532c4a570fd322d1e09a13ccd2a4d5d742efc7a842d3d624c9579,0x2d9c09a7f024dbb32e47622d93962e749fa9df8d894ec53a063f71d0be077aa490ee5116ff317f4e8c738c5dc5d60b3747dd6fac51490decea74540511b820854228c1829e04ed0ca1331a84da6e56f31763991e779,0x17d185d19adf345ba84cb9bce6018dec74b9963551461232b9192e931944231212c79,0x5cff18f5720214252ff7fbd325cb073843c2f53d33b1d9c80c14f6684936dbd8319a2cd0a75b17b23750cc9,0xf7b92ff2a54b5eba7d457dfcd4c40ae0defd3ee8acab566ab9,0x221089d32cf8d174dbe3fbc6e18a49dd279a8215216fc16fb31d7fd5acf352c064c155313ae0ccac8b7aa3ee482fdb1544779,0x739ad19ba4f09a8f4cf2207a85cf1b9,0xddd960810cca22af622401a68d46f99bbc19693797c79,0x750d98191f5942fa4e4e984e32bf07b0d0bda8e4f0e9384f52f94aa9f4e9dea236613a3c2e366db87e36dda55f6678531cb1a9a6eb8c738721aa856e98b2938a598d6195eb6bc8745fd4afa6b2219eccfcb9,0x6bc0d859d06c9f35f12cbb9b4b94a4fc4b0c6264b6e72ed0ee65bb5306e55476631e05fa1120a26fab82cbbc5bddda2d66bc9be00a1e74958736665f1f0659e941f9dbf75400cbee62d920b5fbc5dffdc1da2b40aab71b1bcc61d92ed0ac96eb1a773de277de7f825df0bcffddd87309,0x5961c62231071e45fdcaa466ae88f2e6d14297c05938f5114198efd4c7e309,0x2cdc6eb946526c42f6c88cf218b22d6772cae522907cf4ad32dcef7789a1120e93ce9fc367a273d4804315e6bf6f64346937ec5f17faf7b5b5fecf2e5d80d21fb725dcccf5419783831f8678861dff4c8d4cb09] (by decide +kernel)

private theorem g49 : span 4822 4842 :=
  pass #[0x35fd43b3f6cf37bb0949c91e03237951c8ad42f725fe931f6e5019bcabbeec0d8fd0a2c4909405b2c81daf3f894d2d29726523cb8822b0c6ab39d1ea2e216be4a60d9890daf6eeb878504db5f9dad2d8330d2a68ce9cd5701c3794c2e3f0595b044fca60cdddb66dae5ad4e00154cb0b9,0x3059a66369b79f2962c12fca9ac7705057b64d981f3dbb9509aede3505ff680af65fdeb5888d2133fd484ed40dd21c286e5380c20dfaf7b5b5fecf2e5d80d21fb725dcccf5419783831f8678861dff4c8d2b779,0x7700142ead5ed0a3e24fa20f379,0x2f09c14ece21de6eac93b225a4a7d8a4773520eead60857b878cae67db64a10ed3b0db7911f63c2ae9e20816e4d8dedb1a4822c94ffcaec0e90d96b290745c8790b73b316218130f1f50aa5a1c63c27b3e7eaee5e2657573ded403d61725d2525223259e147b0fb145f61fdbe0771956e7109b00cdc1c848de9ce16793889fd31e639,0x1a25b9a46d548d66df9005d7bf5019f709,0x3b8f3572b848e125c87feac90e6ad3ee3d32bde8252ab7dd263b974c32f4f29a4a940471a1b51181136ba7347591756a35710e79,0xf84934ef4d62afb0157ea58aa85b0ff53583ac5881136ba7347591756a35710e79,0x48c5ea5af1cf46cc52583df7f4a7442cc87552f5c15c5b65e6c63a9985e6e1ed83dc5372dd671f5120f17abf01092e4d9264f9638a1d08d2779,0x453d701320776f28693c2676f199c79,0x3ad4e1aa7fcd7625035fa94377679d398e1,0xf265b2fda3271fc1d0b82b0aa55aab2ca391c8377679d398e1,0x3ad4e1aa7fcd7625035fa94377679d398e1,0x3ad4e1aa7fcd7625035fa94377679d398e1,0x3ad4e1aa7fcd7625035fa94377679d398e1,0x3ad4e1aa7fcd7625035fa94377679d398e1,0x1d479be1ce1fbeb369c79,0x576d85b855e4673b55150314e6e3cb7940cabd09b9f47b1ac6baf035ded2916e2293f6e2a7e16dc740ca0970606f9229b2972f9f54dbea5f709,0x576d85b855e4673b55150314e6e3cb7940cabd09b9f47b1ac6baf035ded2916e2293f6e2a7e16dc740ca0970606f9229b2972f9f54dbea5f709,0xb61c4c06ca4a49a5df25ec3c2064babfc30c1a2bace34a6b9dd5bee954edfada01bf1b42b3c580a35c8500147cb5b839fab8510d541ca6b212e2f6077347b9e485475d2bd9,0x576d85b855e4673b55150314e6e3cb7940cabd09b9f47b1ac6baf035ded2916e2293f6e2a7e16dc740ca0970606f9229b2972f9f54dbea5f709] (by decide +kernel)

private theorem g50 : span 4842 4859 :=
  pass #[0x576d85b855e4673b55150314e6e3cb7940cabd09b9f47b1ac6baf035ded2916e2293f6e2a7e16dc740ca0970606f9229b2972f9f54dbea5f709,0x576d85b855e4673b55150314e6e3cb7940cabd09b9f47b1ac6baf035ded2916e2293f6e2a7e16dc740ca0970606f9229b2972f9f54dbea5f709,0x576d85b855e4673b55150314e6e3cb7940cabd09b9f47b1ac6baf035ded2916e2293f6e2a7e16dc740ca0970606f9229b2972f9f54dbea5f709,0x576d85b855e4673b55150314e6e3cb7940cabd09b9f47b1ac6baf035ded2916e2293f6e2a7e16dc740ca0970606f9229b2972f9f54dbea5f709,0x1ba9a74f532d44a9c5eba5f99d0e13615d8025d013d65af378e126010b80a003d8f0d11db71e53bc0b7fecfc8e834d3f318323bee9ce8bbda5f709,0x1ba9a74f532d44a9c5eba5f99d0e13615d8025d013d65af378e126010b80a003d8f0d11db71e53bc0b7fecfc8e834d3f318323bee9ce8bbda5f709,0x1ba9a74f532d44a9c5eba5f99d0e13615d8025d013d65af378e126010b80a003d8f0d11db71e53bc0b7fecfc8e834d3f318323bee9ce8bbda5f709,0x457da21c70268ad0c0fee1cb791e7fd4da33531fca3e30c1dcb54907b678c3f0e13755f866efa88a1f27c79e71082d3ef0918e58413979,0x951d3c59f0b9fe40dd9,0x6a4557b504cda8b97d46c79,0x45e47e40e0dba4bbc0d19df46ee6bbbc8dc3eb972340da810dba5e9cdd559dc5dc34e271a3ea4228a570b02d7155b4719927c78d324411055045f23079,0x63094da54eceb9fbcb8c6bdb2dd7bef327798cd3db5910b891bc78ed8a8f55348be5aab125aa038dd7b265c4e613b41e65657649c77c092826453fd924debb404773d6198936e76fd57309,0x5f731b1925694a71b92940ffbfdcb17f23d811e8cf2c96c6d9aac8aaed063da22d79aec2e178429f5b09,0x1bd146bebcef70ff594bcea5d6576699675c7253b0752e4a8ca61,0x1fd6bb429cb36a61e168ef4f4771462380b0cf1a70be9e2639273179002627820544fd77817b53ad7e27a10b8f86ed9b7d822fe993233f426460b1c3be4acfe041a7fdc1555179c16abd9,201665449,0x804a7b947dad60a97fba1e0a423bc2bc357d0e4eb10cbc82dc7133d1f537c07df232a1fa7cca7af7cf664b5127974b87c86a41ba40b513b8cb8b2e027edaac4d6b769e6700c64bc5db139c5e4b2abaf475aae223514182dbac7c1a834f1599028ace46458eb70baa52154f736eb030089cab8157a984779] (by decide +kernel)

private theorem g51 : span 4859 4865 :=
  pass #[0x286645d42052a51a0705cd98968a2df816ad40b26604838c5183cef6d3df59628cf6a0dfd7b207edb8d7abea09738e658c4c1ae6b0a6aab7dd21ab46a6f32cc0aecb3be7d7951b1a9e9f0fef98b7a2ad8456d61ad59db68651434fd0ecc33f014a92448184edd70fc79,0x1639e7893945987760f8a491036e6708edc6c1ad93db6e08601a943d7f0316ba31a16d1d0ecc709a4231e5e6824c5e82eb0d68b43faace9fa3f571a17fe92da0e071bce4f01befa6625a92066c85cf0843aa795b942ea0f0d6276a10b02bd4d763b13092d951c6bdbf91a96c130d93c2446de943b30581479,0x402c86db051663385844712768005b71d8985cc08ef4ec85912667552bc09d9ef4cfc717c6f3c79,0x15e7f8e637fdba8e9b59e23ff57fa47709,0x57d580884b5b2318ad0a79,0x19df708dc374ee7b9a0db803657b09949cf117183530d03a785127cc14212c628acd3f1117b5c7c188f2739d9ecea07f9f5c2252b011dcd4582496d9ac1cd3f09d590437726c246bee20a4b54f0c9874f2ed0c4cd1cdcb7cfe6a3ac31bca6588e356f47c480ef2c66c7b547fdaf0e7cc29a64e1] (by decide +kernel)

theorem table : span 0 4865 :=
  (glue (glue (glue (glue (glue g0 (glue g1 g2)) (glue g3 (glue g4 g5))) (glue (glue g6 (glue g7 g8)) (glue (glue g9 g10) (glue g11 g12)))) (glue (glue (glue g13 (glue g14 g15)) (glue g16 (glue g17 g18))) (glue (glue g19 (glue g20 g21)) (glue (glue g22 g23) (glue g24 g25))))) (glue (glue (glue (glue g26 (glue g27 g28)) (glue g29 (glue g30 g31))) (glue (glue g32 (glue g33 g34)) (glue (glue g35 g36) (glue g37 g38)))) (glue (glue (glue g39 (glue g40 g41)) (glue g42 (glue g43 g44))) (glue (glue g45 (glue g46 g47)) (glue (glue g48 g49) (glue g50 g51))))))

theorem uniform (inv : Inv P) (hit : header i=some d)
    (paid : Paid P i z (rate*value d.form z)) : Q P (value d.form z) := by
  obtain ⟨q,good⟩:=table i (Nat.zero_le _) (header_bound hit)
  exact ok_sound inv hit good paid

theorem floor_cash {h b : ℕ} (inv : Inv P) (lo : Below old P b)
    (gd : Guard h) (res : Residual h) (five : h%8=7) (floor : Floor (parent h))
    (size : rate*parent h < old b) : Q P (parent h) := by
  classical
  obtain ⟨w,picked,hit,physical,_⟩ := pick_spec (h/8)
  have eq : value w.claim.form w.parameter=parent h :=
    physical.trans (Row314OwnTwoLift.compFive_parent five).symm
  rw [←eq]
  apply uniform inv hit
  intro t used bound
  have row:=(Row314ActualTerminalBounds.bounds bounds_safe used hit).1.1
  have marked : PowerThreadPair.Marked t :=
    floor_mark (extra:=Extra) gd res five floor picked used
  have cheap : old t=t := Row314CostlyTerminalLift.at_discount marked
  rw [eq] at bound
  exact lo t (by omega) (by omega) (by rw [cheap];exact bound.trans_lt size)

theorem factor {h b : ℕ} (inv : Inv P) (lo : Below old P b)
    (gd : Guard h) (res : Residual h) (five : h%8=7) (floor : Floor (parent h))
    (size : K*parent h ≤ 2^178*old b) : Q P (parent h) := by
  apply floor_cash inv lo gd res five floor
  have lim:=(Nat.mul_lt_mul_of_pos_right gain.1 (show 0<parent h by unfold parent;omega)).trans_le size
  rw [Nat.mul_assoc] at lim
  exact lt_of_mul_lt_mul_left lim (Nat.zero_le _)
#print axioms gain
#print axioms shrink_iff
#print axioms normalize
#print axioms price
#print axioms get_header
#print axioms priced
#print axioms read_sound
#print axioms link_sound
#print axioms go_sound
#print axioms ok_sound
#print axioms pass
#print axioms glue
#print axioms table
#print axioms uniform
#print axioms floor_cash
#print axioms factor
end CollatzConjecture.PowerGate504Paths
