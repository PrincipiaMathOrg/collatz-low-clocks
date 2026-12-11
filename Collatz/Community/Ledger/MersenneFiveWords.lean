import Collatz.Community.Ledger.MixedMersenneDonor
namespace CollatzConjecture.MersenneFiveWords
open Function MixedNamedEvenHelper
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

abbrev Form := ℕ × ℕ
def val (k : ℕ) (f : Form) := f.1+f.2*k
def base (k : ℕ) := 2^64*(16+81*k)

theorem coordinate (s : ℕ) : ∃ k,2^(a (9*s))=base k := by
  have h : ((2:ℕ)^(a (9*s)-64))%81=16 := by
    induction s with
    | zero => decide +kernel
    | succ s ih =>
      rw [show a (9*(s+1))-64=a (9*s)-64+54 by unfold a;omega,pow_add,Nat.mul_mod,ih]
      decide +kernel
  let k:=2^(a (9*s)-64)/81
  have f:=Nat.mod_add_div (2^(a (9*s)-64)) 81
  rw [h] at f
  refine ⟨k,?_⟩
  unfold base k
  rw [f,←pow_add];congr 1;unfold a;omega

private theorem lab {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (j n : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

private def ok (x y : Form) (j l : ℕ) : Bool := decide (
  x.2%2^j=0 ∧ y.2%2^l=0 ∧ shortcutStep^[j] x.1=shortcutStep^[l] y.1 ∧
  shortcutSlope j x.1*(x.2/2^j)=shortcutSlope l y.1*(y.2/2^l))

private theorem follow {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (k : ℕ)
    (x y : Form) (j l : ℕ) (h : ok x y j l=true) : P (val k x) ↔ P (val k y) := by
  obtain ⟨hx,hy,eq,sl⟩:=of_decide_eq_true h
  have tr (v : Form) (i : ℕ) (hh : v.2%2^i=0) :
      shortcutStep^[i] (val k v)=shortcutStep^[i] v.1+shortcutSlope i v.1*(v.2/2^i)*k := by
    have e:=Nat.mod_add_div v.2 (2^i)
    rw [hh,zero_add] at e
    unfold val
    conv_lhs => rw [←e,Nat.mul_assoc,shortcutIterate_add_pow]
    rw [Nat.mul_assoc]
  have path:=lab inv j (val k x)
  rw [tr x j hx,eq,sl,←tr y l hy] at path
  exact path.trans (lab inv l _).symm

def M5 : Form := (9223372036854775807,46693320936577302528)
def M24 : Form := (17592186044415,89060441849856)
def L0 : Form := (196765270119568550548,996124179980315787264)
def L1 : Form := (249031044995078946772,1260719665287587168256)
def L2 : Form := (147573952589676412891,747093134985236840448)
def L3 : Form := (252428641478023053259,1277919997482491707392)
def L4 : Form := (32794211686594757131,166020696663385964544)
def U0 : Form := (1770887431076116954931,8965117619822842085376)
def U1 : Form := (2241279404955710520947,11346476987588284514304)
def U2 : Form := (1328165573307087716018,6723838214867131564032)
def U3 : Form := (2271857773302207479330,11501279977342425366528)
def U4 : Form := (295147905179352814178,1494186269970473680896)

def gates : List Form := [L0,L1,L2,L3,L4]

def normal (x : ℕ) : Prop :=
  (x%288=244 ∧ ¬2^19 ∣ 56+72*(x/288) ∧ x/288%12≠9) ∨
  (x%144=91 ∧ ¬2^23 ∣ 3*x-1 ∧ x/144%8≠5)

theorem source_fee_row (k : ℕ) : normal (base k-12) := by
  left;unfold base;refine ⟨by omega,?_,by omega⟩
  rintro ⟨m,hm⟩;omega

theorem tariff (k : ℕ) (f : Form) (hf : f∈gates) :
    normal (val k f) ∧ 0<val k f ∧ val k f%9=1 ∧ val k f<base k-12 := by
  simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · unfold val L0 base
    refine ⟨?_,by omega,by omega,by omega⟩
    left;refine ⟨by omega,?_,by omega⟩
    rintro ⟨m,hm⟩;omega
  · unfold val L1 base
    refine ⟨?_,by omega,by omega,by omega⟩
    left;refine ⟨by omega,?_,by omega⟩
    rintro ⟨m,hm⟩;omega
  · unfold val L2 base
    refine ⟨?_,by omega,by omega,by omega⟩
    right;refine ⟨by omega,?_,by omega⟩
    rintro ⟨m,hm⟩;omega
  · unfold val L3 base
    refine ⟨?_,by omega,by omega,by omega⟩
    right;refine ⟨by omega,?_,by omega⟩
    rintro ⟨m,hm⟩;omega
  · unfold val L4 base
    refine ⟨?_,by omega,by omega,by omega⟩
    right;refine ⟨by omega,?_,by omega⟩
    rintro ⟨m,hm⟩;omega

theorem chain {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (k : ℕ)
    (paid : ∀ f∈gates,P (val k f) ↔ P (9*val k f-1)) :
    P (base k/32-1) ↔ P (base k/2^24-1) := by
  have h0:=follow inv k M5 L0 0 6 (by decide +kernel)
  have h1:=follow inv k U0 L1 14 8 (by decide +kernel)
  have h2:=follow inv k U1 U2 20 24 (by decide +kernel)
  have h3:=follow inv k L2 U3 32 9 (by decide +kernel)
  have h4:=follow inv k L3 L4 12 36 (by decide +kernel)
  have h5:=follow inv k U4 M24 42 18 (by decide +kernel)
  have q0 : P (val k L0) ↔ P (val k U0) := by
    have h:=paid L0 (by simp [gates])
    rwa [show 9*val k L0-1=val k U0 by unfold val L0 U0;omega] at h
  have q1 : P (val k L1) ↔ P (val k U1) := by
    have h:=paid L1 (by simp [gates])
    rwa [show 9*val k L1-1=val k U1 by unfold val L1 U1;omega] at h
  have q2 : P (val k L2) ↔ P (val k U2) := by
    have h:=paid L2 (by simp [gates])
    rwa [show 9*val k L2-1=val k U2 by unfold val L2 U2;omega] at h
  have q3 : P (val k L3) ↔ P (val k U3) := by
    have h:=paid L3 (by simp [gates])
    rwa [show 9*val k L3-1=val k U3 by unfold val L3 U3;omega] at h
  have q4 : P (val k L4) ↔ P (val k U4) := by
    have h:=paid L4 (by simp [gates])
    rwa [show 9*val k L4-1=val k U4 by unfold val L4 U4;omega] at h
  have first : base k/32-1=val k M5 := by unfold val base M5;omega
  have last : base k/2^24-1=val k M24 := by unfold val base M24;omega
  rw [first,last]
  exact h0.trans (q0.trans (h1.trans (q1.trans (h2.trans (q2.symm.trans
    (h3.trans (q3.symm.trans (h4.trans (q4.trans h5)))))))))

#print axioms chain
#print axioms tariff
end CollatzConjecture.MersenneFiveWords
