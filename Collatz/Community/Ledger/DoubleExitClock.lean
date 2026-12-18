import Collatz.Community.Ledger.ThreeHalvingBarrier
import Collatz.Community.Ledger.OddForkTwoRuns

/- A sharp time result for the last two edges. This part uses no
   ternary divisibility of n and no survival hypothesis. -/
namespace CollatzConjecture.DoubleExitClock
open Function FirstForkClock
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Price the two forced edges. An arrival exactly on time is unique,
    and the condition for attaining the bound is a single divisibility. -/
theorem sharp {n p z X : ℕ} (_hn : 0<n) (hz : n≤z) (hr : z%3≠2) (hx : 3*z+1=2*X)
    (lo : 2*(3^p*n) < 3*(2^p*(2*z+1))) (hi : 2^p*(2*z+1) ≤ 3^p*n) :
    (∀ m j : ℕ, m<n → shortcutStep^[j] m=X → p+2≤j) ∧
    ((∃ m, 0 < m ∧ m<n ∧ shortcutStep^[p+2] m=X) ↔ 3^p ∣ 2*z+1) ∧
    (∀ m : ℕ, m<n → shortcutStep^[p+2] m=X → 3^p*(m+1)=2^p*(2*z+1)) := by
  have hp : 0<p := by by_contra! h;rw [show p=0 by omega,pow_zero,pow_zero,one_mul,one_mul] at hi;omega
  have main {m j : ℕ} (hm : m<n) (hs : shortcutStep^[j] m=X) :
      p+2≤j ∧ (j=p+2 → 3^p*(m+1)=2^p*(2*z+1)) := by
    obtain ⟨i,rfl,he⟩ := peel hs (by omega)
    rcases he with he|he
    · have hq : p<shortcutOddCount i m := by
        by_contra! h
        have ht := ceiling h
        rw [he] at ht
        have hh := ht.trans (Nat.mul_le_mul_left _ (show m+1 ≤ n by omega))
        have ht' := Nat.mul_le_mul_left (2^p) (show 3*(2*z+1)≤2*(2*X+1) by omega)
        linarith only [lo,hh,ht']
      have hle := shortcutOddCount_le i m
      refine ⟨by omega,?_⟩
      intro h
      have heq : shortcutOddCount i m=i := by omega
      have hf := full heq
      rw [he,show i=p+1 by omega,pow_succ,pow_succ 3] at hf
      have ht' : 3 ∣ 2^(p+1)*(2*X+1) :=
        ⟨3^p*(m+1),by rw [pow_succ,hf];ring⟩
      have hz3 := (show Nat.Coprime 3 (2^(p+1)) from
        (show Nat.Coprime 3 2 by decide).pow_right _).dvd_of_dvd_mul_left ht'
      omega
    · have hi' : shortcutStep^[i] m=z := by omega
      obtain ⟨l,rfl,hl⟩ := peel hi' (by omega)
      have h2 : shortcutStep^[l] m=2*z := by omega
      have hq : p ≤ shortcutOddCount l m := by
        by_contra! h
        have ht := ceiling (m:=m) (j:=l) (u:=p-1) (by omega)
        rw [h2] at ht
        have hh := ht.trans (Nat.mul_le_mul_left _ (show m+1 ≤ n by omega))
        have h3 : 3^p=3^(p-1)*3 := by rw [←pow_succ,Nat.sub_add_cancel hp]
        have h4 : 2^p=2^(p-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel hp]
        rw [h3,h4] at lo
        linarith only [lo,hh]
      have hle := shortcutOddCount_le l m
      refine ⟨by omega,?_⟩
      intro h
      have hf := full (show shortcutOddCount l m=l by omega)
      rw [h2,show l=p by omega] at hf
      exact hf.symm
  refine ⟨fun _ _ hm he => (main hm he).1,⟨?_,?_⟩,fun _ hm he => (main hm he).2 rfl⟩
  · rintro ⟨m,_,hm,he⟩
    exact ((show Nat.Coprime 3 2 by decide).pow_left p |>.pow_right p).dvd_of_dvd_mul_left
      ⟨m+1,((main hm he).2 rfl).symm⟩
  · rintro ⟨v,hv⟩
    have hvp : 0<v := Nat.pos_of_ne_zero (by rintro rfl;simp at hv)
    have he : 2≤2^p*v := (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤p from hp)).trans
      (Nat.le_mul_of_pos_right _ hvp)
    have hsmall : 2^p*v≤n := by
      rw [hv,mul_left_comm] at hi
      exact Nat.le_of_mul_le_mul_left hi (by positivity)
    refine ⟨2^p*v-1,by omega,by omega,?_⟩
    rw [iterate_succ_apply',iterate_succ_apply',shortcutIterate_two_pow_mul_sub_one,←hv,
      Nat.add_sub_cancel,shortcutStep_two_mul,shortcutStep_of_mod_two_eq_one (by omega : z%2=1),hx]
    omega

/-- For O^a E O^(b+1) EE the time lower bound is f-5, where f=a+b+4.
    It is attained exactly for at most three opening odds. -/
theorem deadline {n a b u v p z X : ℕ} (hn : 11≤n) (ha : 0<a) (he : a+b=p+3)
    (hu : n+1=2^a*u) (hv : 3^a*u+1=2^(b+2)*v)
    (hz : 2*z+1=3^b*v) (hx : 3*z+1=2*X) (hl : n≤z) :
    (∀ m j : ℕ, m<n → shortcutStep^[j] m=X → p+2≤j) ∧
    ((∃ m, 0 < m ∧ m<n ∧ shortcutStep^[p+2] m=X) ↔ a≤3) ∧
    (∀ m : ℕ, m<n → shortcutStep^[p+2] m=X → 3^p*(m+1)=2^p*(2*z+1)) := by
  have h3 := (dvd_pow_self 3 ha.ne').trans (dvd_mul_right (3^a) u)
  have hv3 : ¬3 ∣ v := by
    intro h
    have := h.trans (dvd_mul_left v (2^(b+2)))
    omega
  have hr : z%3≠2 := by
    cases b with
    | zero => norm_num at hv hz;omega
    | succ b => rw [pow_succ',mul_assoc] at hz;omega
  have eq : 32*(2^p*(2*z+1))=27*3^p*(n+1)+2^a*3^b := by
    calc
      _ = 2^a*3^b*(2^(b+2)*v) := by
        rw [hz,←mul_assoc,show 32*2^p=2^(a+(b+2)) by rw [show a+(b+2)=p+5 by omega,pow_add];ring]
        rw [pow_add];ring
      _ = 3^(a+b)*(n+1)+2^a*3^b := by rw [←hv,hu,pow_add];ring
      _ = _ := by rw [he,pow_add];ring
  have hu' : 2^a*3^b ≤ 27*3^p := by
    apply (Nat.mul_le_mul_right (3^b) (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) a)).trans
    rw [←pow_add,he,pow_add];exact le_of_eq (by ring)
  have lo : 2*(3^p*n)<3*(2^p*(2*z+1)) := by
    linarith only [eq,Nat.zero_le (2^a*3^b),Nat.zero_le (3^p*n),show 0<3^p by positivity]
  have hi : 2^p*(2*z+1) ≤ 3^p*n := by
    linarith only [eq,hu',Nat.mul_le_mul_left (3^p) hn,Nat.zero_le (3^p)]
  have iff' : 3^p ∣ 2*z+1 ↔ a≤3 := by
    rw [hz]
    constructor
    · intro h
      by_contra! hno
      obtain ⟨l,hl⟩ := (pow_dvd_pow 3 (by omega : b+1≤p)).trans h
      rw [pow_succ,mul_assoc] at hl
      exact hv3 ⟨l,Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^b) hl⟩
    · exact fun h => (pow_dvd_pow 3 (by omega : p≤b)).trans (dvd_mul_right _ _)
  obtain ⟨h1,h2,h3⟩ := sharp (by omega) hl hr hx lo hi
  exact ⟨h1,h2.trans iff',h3⟩

def start : ℕ := 18357008287384323867
def visitor : ℕ := 15488725742480523263
def target : ℕ := 192671986232818661764286378

/-- A small member of the shifted class, outside the 35-odd family.
    The verification uses two run identities and the general deadline. -/
theorem instance48 :
    start<2^71 ∧ 3^16 ∣ start-3 ∧ ¬2^35 ∣ start+1 ∧
    (∀ i, 0 < i → i ≤ 71 → start < shortcutStep^[i] start) ∧
    shortcutStep^[48] start=target ∧
    (∀ m j : ℕ, m < start → shortcutStep^[j] m=target → 43≤j) ∧
    (∀ m : ℕ, 0 < m ∧ m < start ∧ shortcutStep^[43] m=target ↔ m=visitor) := by
  let u : ℕ := 4589252071846080967
  let v : ℕ := 2347819
  let z : ℕ := (3^42*v-1)/2
  have hu : start+1=2^2*u := by decide
  have hv : 3^2*u+1=2^(42+2)*v := by decide
  have hs := (OddForkTwoRuns.two_runs (a:=2) (b:=43) (L:=71)
    (by decide) hu ⟨v,hv⟩ (by decide)).1
  have hX : shortcutStep^[48] start=target := by
    have h1 := shortcutIterate_two_pow_mul_sub_one_add_one 2 (by decide : 0<u)
    rw [←hu,Nat.add_sub_cancel] at h1
    have h2 : shortcutStep^[3] start=2^43*v-1 := by
      rw [show 3=2+1 by rfl,iterate_succ_apply',show shortcutStep^[2] start=2*(2^43*v-1) by
        rw [show 3^2*u=2*(2^43*v-1)+1 by decide] at h1;omega,shortcutStep_two_mul]
    rw [show 48=2+(43+3) by rfl,iterate_add_apply,iterate_add_apply shortcutStep 43,
      h2,shortcutIterate_two_pow_mul_sub_one,show 3^43*v-1=2^2*target by decide,shortcutIterate_two_pow_mul]
  obtain ⟨h1,h2,h3⟩ := deadline (a:=2) (b:=42) (p:=41) (z:=z) (X:=target)
    (by decide) (by decide) (by decide) hu hv (by decide) (by decide) (by decide)
  have unique {m : ℕ} (hm : m < start) (he : shortcutStep^[43] m=target) : m=visitor := by
    have hb := h3 m hm he
    have hu' : 3^41*(visitor+1)=2^41*(2*z+1) := by decide
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^41) (hb.trans hu'.symm))
  refine ⟨by decide,by decide,by decide,hs,hX,h1,?_⟩
  intro m
  constructor
  · exact fun h => unique h.2.1 h.2.2
  · intro hmv
    rw [hmv]
    obtain ⟨w,hw,hlt,he⟩ := h2.mpr (by decide)
    rw [← unique hlt he]
    exact ⟨hw,hlt,he⟩

#print axioms sharp
#print axioms deadline
#print axioms instance48

end CollatzConjecture.DoubleExitClock
