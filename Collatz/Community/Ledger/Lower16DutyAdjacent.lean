import Collatz.Community.Ledger.Lower16DutyIsolation
namespace CollatzConjecture.Lower16DutyAdjacent
open Lower16DutyEndpoints (X z b)
open Lower16DutyIsolation (eval peers)
open Lower16SiblingPaths (B D F accepts)
open Lower16DutyContraction (period steps1 steps2)
open NativeUpperPathAPI (Form value upper Q)
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 2048
def Status (f : Form) (c m : ℕ) := ∀ t u,X t=86+2^43*u → eval f (z t) 63=c+m*u
private theorem index_nonnegative {p r t n : ℤ} (hp : 0≤p) (hr : r<p) (ht : 0≤t)
    (edge : p*n=t-r) : 0≤n :=by
  by_contra! hn
  have neg : n≤ -1 :=by omega
  have bound:=mul_le_mul_of_nonneg_left neg hp
  rw [edge,mul_neg_one] at bound
  omega
private theorem solveIndex {a c p s r v i k t u : ℤ} (pp : 0<p) (hr : r<p)
    (ht : 0≤t) (base : a+s*r=c+p*v) (bez : i*s=1+p*k) (raw : a+s*t=c+p*u) :
    ∃ n : ℕ,t=r+p*n ∧ u=v+s*n :=by
  have diff : p*(u-v)=s*(t-r) :=by linear_combination base-raw
  let n:=i*(u-v)-k*(t-r)
  have edge : p*n=t-r :=by
    calc
      _ = i*(p*(u-v))-(p*k)*(t-r) :=by dsimp [n];ring
      _ = (i*s-p*k)*(t-r) :=by rw [diff];ring
      _ = t-r :=by rw [bez];ring
  have pos:=index_nonnegative pp.le hr ht edge
  have h₂ : p*((u-v)-s*n)=0 :=by linear_combination diff-s*edge
  have h₃:=(mul_eq_zero.mp h₂).resolve_left pp.ne'
  refine ⟨n.toNat,?_,?_⟩
  · rw [Int.toNat_of_nonneg pos]
    linear_combination -edge
  · rw [Int.toNat_of_nonneg pos]
    linear_combination h₃
private theorem addr {t u : ℕ} (hit : X t=86+2^43*u) :
    ∃ v,t=2576880727989+8796093022208*v ∧ u=1187226106700018415+3^39*v :=by

  have raw : ( 89603608130323343 : ℤ)+4052555153018976267*(t:ℤ)=86+8796093022208*(u:ℤ) :=by exact_mod_cast (show 89603608130323343+4052555153018976267*t=86+8796093022208*u from hit)
  obtain ⟨n,ht,hu⟩:=solveIndex (r:= 2576880727989) (v:= 1187226106700018415) (i:= 5901433754531) (k:= 2718921424744249672) (by decide) (by decide) (Int.natCast_nonneg _) (by decide +kernel) (by decide +kernel) raw
  exact ⟨n,by exact_mod_cast ht,by exact_mod_cast hu⟩
theorem bl : Status B 2 (3^23) :=by
  intro t u eq
  obtain ⟨v,rfl,rfl⟩:=addr eq
  clear eq
  change shortcutStep^[93] (value B (z (2576880727989+8796093022208*v)))=2+3^23*(1187226106700018415+3^39*v)
  have left : value B (z (2576880727989+8796093022208*v))=13876874696899582034366493628485778+47368230654086048064431914324328448*v :=by dsimp [z,value,B,upper];omega
  rw [left,show 2+3^23*(1187226106700018415+3^39*v)=111769239671142816487538099207+381520424476945831628649898809*v by ring]
  exact lift (i:=93) (j:=0) (b:=13876874696899582034366493628485778) (n:=111769239671142816487538099207) (bs:=47368230654086048064431914324328448) (ns:=381520424476945831628649898809) (by decide +kernel) v
theorem bu : Status (upper B) 1 (3^23) :=by
  intro t u eq
  obtain ⟨v,rfl,rfl⟩:=addr eq
  clear eq
  change shortcutStep^[93] (value (upper B) (z (2576880727989+8796093022208*v)))=1+3^23*(1187226106700018415+3^39*v)
  have left : value (upper B) (z (2576880727989+8796093022208*v))=124891872272096238309298442656372001+426314075886774432579887228918956032*v :=by dsimp [z,value,B,upper];omega
  rw [left,show 1+3^23*(1187226106700018415+3^39*v)=111769239671142816487538099206+381520424476945831628649898809*v by ring]
  exact lift (i:=93) (j:=0) (b:=124891872272096238309298442656372001) (n:=111769239671142816487538099206) (bs:=426314075886774432579887228918956032) (ns:=381520424476945831628649898809) (by decide +kernel) v
theorem dl : Status D 1 (3^23) :=by
  intro t u eq
  obtain ⟨v,rfl,rfl⟩:=addr eq
  clear eq
  change shortcutStep^[112] (value D (z (2576880727989+8796093022208*v)))=1+3^23*(1187226106700018415+3^39*v)
  have left : value D (z (2576880727989+8796093022208*v))=13690097077734100428145250764415122+46730671726813448656774466962980864*v :=by dsimp [z,value,D,upper];omega
  rw [left,show 1+3^23*(1187226106700018415+3^39*v)=111769239671142816487538099206+381520424476945831628649898809*v by ring]
  exact lift (i:=112) (j:=0) (b:=13690097077734100428145250764415122) (n:=111769239671142816487538099206) (bs:=46730671726813448656774466962980864) (ns:=381520424476945831628649898809) (by decide +kernel) v
theorem du : Status (upper D) 1 (3^17) :=by
  intro t u eq
  obtain ⟨v,rfl,rfl⟩:=addr eq
  clear eq
  change shortcutStep^[112] (value (upper D) (z (2576880727989+8796093022208*v)))=1+3^17*(1187226106700018415+3^39*v)
  have left : value (upper D) (z (2576880727989+8796093022208*v))=123210873699606903853307256879736097+420576045541321037910970202666827776*v :=by dsimp [z,value,D,upper];omega
  rw [left,show 1+3^17*(1187226106700018415+3^39*v)=153318572937095770216101646+523347633027360537213511521*v by ring]
  exact lift (i:=112) (j:=0) (b:=123210873699606903853307256879736097) (n:=153318572937095770216101646) (bs:=420576045541321037910970202666827776) (ns:=523347633027360537213511521) (by decide +kernel) v
theorem fl : Status F 1 (3^17) :=by
  intro t u eq
  obtain ⟨v,rfl,rfl⟩:=addr eq
  clear eq
  change shortcutStep^[109] (value F (z (2576880727989+8796093022208*v)))=1+3^17*(1187226106700018415+3^39*v)
  have left : value F (z (2576880727989+8796093022208*v))=1711262134716762553518156345551890+5841333965851681082096808370372608*v :=by dsimp [z,value,F,upper];omega
  rw [left,show 1+3^17*(1187226106700018415+3^39*v)=153318572937095770216101646+523347633027360537213511521*v by ring]
  exact lift (i:=109) (j:=0) (b:=1711262134716762553518156345551890) (n:=153318572937095770216101646) (bs:=5841333965851681082096808370372608) (ns:=523347633027360537213511521) (by decide +kernel) v
theorem fu : Status (upper F) 1 (3^20) :=by
  intro t u eq
  obtain ⟨v,rfl,rfl⟩:=addr eq
  clear eq
  change shortcutStep^[109] (value (upper F) (z (2576880727989+8796093022208*v)))=1+3^20*(1187226106700018415+3^39*v)
  have left : value (upper F) (z (2576880727989+8796093022208*v))=15401359212450862981663407109967009+52572005692665129738871275333353472*v :=by dsimp [z,value,F,upper];omega
  rw [left,show 1+3^20*(1187226106700018415+3^39*v)=4139601469301585795834744416+14130386091738734504764811067*v by ring]
  exact lift (i:=109) (j:=0) (b:=15401359212450862981663407109967009) (n:=4139601469301585795834744416) (bs:=52572005692665129738871275333353472) (ns:=14130386091738734504764811067) (by decide +kernel) v
theorem word {f : Form} {c m : ℕ} (st : Status f c m)
    (cy : ∀ n,shortcutStep^[2] (c+4*n)=c+3*n) {t j w : ℕ}
    (hit : X t=86+2^43*(4^j*w)) : eval f (z t) (63+2*j)=c+m*(3^j*w) :=by
  have init:=st t (4^j*w) hit
  change shortcutStep^[f.e+63] (value f (z t))=_ at init
  unfold eval
  rw [show f.e+(63+2*j)=2*j+(f.e+63) by omega,Function.iterate_add_apply,init,
    show m*(4^j*w)=4^j*(m*w) by ring,period c cy];ring
theorem pair_at {t j w : ℕ} (hit : X t=86+2^43*(4^j*w)) :
    shortcutStep^[93+2*j] (b t)=2+3^23*(3^j*w) ∧ shortcutStep^[93+2*j] (9*b t-1)=1+3^23*(3^j*w) :=by
  have l:=word bl steps2 hit
  have u:=word bu steps1 hit
  change shortcutStep^[30+(63+2*j)] (value (upper B) (z t))=_ at u
  rw [NativeUpperPathAPI.upper_value (by decide : 0<B.a)] at u
  rw [show 93+2*j=30+(63+2*j) by omega];exact ⟨l,u⟩
theorem collapse (n : ℕ) : shortcutStep^[3] (5+8*n)=shortcutStep^[3] (4+8*n) :=
  lift (i:=3) (j:=3) (b:=5) (n:=4) (bs:=8) (ns:=8) (by decide +kernel) n
theorem early_value (n : ℕ) : shortcutStep^[2] (5+8*n)=4+6*n :=
  lift (i:=2) (j:=0) (b:=5) (n:=4) (bs:=8) (ns:=6) (by decide +kernel) n
private theorem other (n : ℕ) : shortcutStep^[2] (4+8*n)=1+2*n :=
  lift (i:=2) (j:=0) (b:=4) (n:=1) (bs:=8) (ns:=2) (by decide +kernel) n
def Digit (j w : ℕ):=3^23*(3^j*w)%8=3
theorem digit_values (q : ℕ) (ph : q%8=3) :
    2+q=5+8*(q/8) ∧ 1+q=4+8*(q/8) :=by omega
private theorem not_close (n : ℕ) : 4+6*n≠1+2*n :=by omega
theorem endpoint {t j w : ℕ} (hit : X t=86+2^43*(4^j*w)) (digit : Digit j w) :
    ∃ n, shortcutStep^[93+2*j] (b t)=5+8*n ∧ shortcutStep^[93+2*j] (9*b t-1)=4+8*n :=by
  let q:=3^23*(3^j*w)
  have ph : q%8=3:=digit
  have vals:=pair_at hit
  exact ⟨q/8,vals.1.trans (digit_values q ph).1, vals.2.trans (digit_values q ph).2⟩
theorem first {t j w : ℕ} (hit : X t=86+2^43*(4^j*w)) (digit : Digit j w) :
    shortcutStep^[96+2*j] (b t)=shortcutStep^[96+2*j] (9*b t-1) ∧
    ∀ i<96+2*j,shortcutStep^[i] (b t)≠shortcutStep^[i] (9*b t-1) :=by
  obtain ⟨n,l,u⟩:=endpoint hit digit
  constructor
  · rw [show 96+2*j=3+(93+2*j) by omega,Function.iterate_add_apply (m:=3) (n:=93+2*j),
      Function.iterate_add_apply (m:=3) (n:=93+2*j),l,u,collapse]
  intro i early eq
  have late : shortcutStep^[95+2*j] (b t)=shortcutStep^[95+2*j] (9*b t-1) :=by
    rw [show 95+2*j=(95+2*j-i)+i by omega,Function.iterate_add_apply (m:=95+2*j-i) (n:=i),
      Function.iterate_add_apply (m:=95+2*j-i) (n:=i),eq]
  rw [show 95+2*j=2+(93+2*j) by omega,Function.iterate_add_apply (m:=2) (n:=93+2*j),
    Function.iterate_add_apply (m:=2) (n:=93+2*j),l,u,early_value,other] at late
  exact not_close n late
#print axioms pair_at
#print axioms first
end CollatzConjecture.Lower16DutyAdjacent
