import Collatz.Community.Ledger.SparseDigitPath
namespace CollatzConjecture.SparseDigitCost
open Function SparseReverseBlocks SparseReverseClock
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

def chunks (e : ℕ) := (3*e+71)/14
def reach (e : ℕ) := 12*chunks e-4
def tail (e : ℕ) := reach e-e

theorem budget {g e : ℕ} (fee : 2*g≤5*(e+4)+2) :
    e < reach e ∧ g+tail e+22 ≤ 19*chunks e ∧
    9*196609*2^tail e*(2*2^g) < 3^(e+4+tail e) := by
  have sz : e < reach e := by unfold reach chunks;omega
  have cnt : g+tail e+22 ≤ 19*chunks e := by unfold tail reach chunks;omega
  refine ⟨sz,cnt,?_⟩
  calc
    _ = (9*196609*2)*2^(g+tail e) := by rw [pow_add];ring
    _ < 2^22*2^(g+tail e) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 2^(g+tail e+22) := by rw [pow_add (2:ℕ) (g+tail e) 22,mul_comm]
    _ ≤ 2^(19*chunks e) := Nat.pow_le_pow_right (by decide) cnt
    _ ≤ 3^(12*chunks e) := by rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [show e+4+tail e=12*chunks e by unfold tail reach chunks;omega]

theorem shrink {x y g q d : ℕ} (px : 0<x) (py : 0<y)
    (bound : 3^q*y≤2^g*x) (margin : 9*196609*2^d*(2*2^g)<3^(q+d))
    (phase : 3^d ∣ y+1) :
    ∃ u, 0<u ∧ 9*196609*u<x ∧ shortcutStep^[d] u=y := by
  obtain ⟨z,hz⟩:=phase
  have pz : 0<z := by by_contra! he;rw [show z=0 by omega,mul_zero] at hz;omega
  have eq : shortcutStep^[d] (2^d*z-1)=y := by
    rw [(Row314HeavyEscape.ascent d z pz).1,←hz,Nat.add_sub_cancel]
  have pos : 0<2^d*z-1 := by
    by_contra! fail
    rw [show 2^d*z-1=0 by omega] at eq
    have zero : shortcutStep^[d] 0=0 := by
      simpa using Row314HeavyEscape.halve d 0
    rw [zero] at eq;omega
  refine ⟨_,pos,?_,eq⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=3^(q+d))
  calc
    _ ≤ 3^(q+d)*(9*196609*(2^d*z)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    _ = (9*196609*2^d)*(3^q*(3^d*z)) := by rw [pow_add];ring
    _ ≤ (9*196609*2^d)*(3^q*(2*y)) := by
      rw [←hz];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = (9*196609*2^d)*(2*(3^q*y)) := by ring
    _ ≤ (9*196609*2^d)*(2*(2^g*x)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound)
    _ = (9*196609*2^d*(2*2^g))*x := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right margin px

private theorem inverse_digit (p w m : ℕ) (mp : 0 < m) :
    ∃ r<3^m, ∀ z : ℕ, 3^m ∣ w+2^(p+4)*(r+3^m*z) := by
  let d:=3^m
  have gt : 1<d := Nat.one_lt_pow mp.ne' (by decide)
  have cop : Nat.Coprime (2^(p+4)) d := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  obtain ⟨u,_,hu⟩:=Nat.exists_mul_mod_eq_one_of_coprime cop gt
  let r:=u*(d-w%d)%d
  have p0 : 0<d := by omega
  refine ⟨r,Nat.mod_lt _ p0,?_⟩
  intro z
  have rel : r+d*z ≡ u*(d-w%d) [MOD d] := by
    unfold Nat.ModEq r;rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
  have eq : 2^(p+4)*u ≡ 1 [MOD d] := by unfold Nat.ModEq;rw [hu,Nat.mod_eq_of_lt gt]
  have hit:=rel.mul_left (2^(p+4))
  rw [←Nat.mul_assoc] at hit
  have h:=(hit.trans (eq.mul_right _)).add_left w
  apply (h.dvd_iff (dvd_refl _)).mpr
  rw [one_mul]
  have t:=Nat.mod_lt w p0
  have s:=Nat.mod_add_div w d
  exact ⟨w/d+1,by rw [Nat.mul_add,Nat.mul_one];omega⟩

theorem phase {a e : ℕ} (sm : a < 3^e) :
    ∃ g A, A < 3^reach e ∧ e < reach e ∧ g+22≤19*chunks e ∧
      ∀ j : ℕ, let k:=A+3^reach e*j
        (∃ n, k=a+3^e*n) ∧ Short g k := by
  let X:=89+1296*a
  have cost : SparseDigitPath.score X=2 := by
    unfold SparseDigitPath.score
    rw [show X%81=8 by unfold X;omega];decide +kernel
  obtain ⟨g,y,un,cash,bnd,go⟩:=SparseDigitPath.read (e+4) X (by unfold X;omega)
  obtain ⟨sz,cnt,margin⟩:=budget (e:=e) (g:=g) (by omega)
  let d:=tail e
  obtain ⟨r,hr,hit⟩:=inverse_digit g (y+1) d (by unfold d tail;omega)
  have sh : e+d=reach e := by unfold d tail;omega
  refine ⟨g+d,a+3^e*r,?_,sz,cnt,?_⟩
  · calc
      _ < 3^e*(r+1) := by rw [mul_add,mul_one];omega
      _ ≤ 3^e*3^d := Nat.mul_le_mul_left _ hr
      _ = _ := by rw [←pow_add,sh]
  intro j
  let n:=r+3^d*j
  have ek : a+3^e*r+3^reach e*j=a+3^e*n := by rw [←sh,pow_add];unfold n;ring
  dsimp only
  rw [ek]
  refine ⟨⟨n,rfl⟩,?_⟩
  let Y:=y+2^g*(16*n)
  let Z:=X+3^(e+4)*(16*n)
  have eq : Z=9*buyer (a+3^e*n)-1 := by
    unfold Z X buyer
    rw [pow_add]
    have w : 89+1296*a+3^e*3^4*(16*n)+1=9*(10+144*(a+3^e*n)) := by ring
    omega
  have pay : 3^(e+4)*Y≤2^g*Z := by
    unfold Y Z
    rw [mul_add,mul_add (2^g),show 3^(e+4)*(2^g*(16*n))=2^g*(3^(e+4)*(16*n)) by ring]
    exact Nat.add_le_add_right bnd _
  have div : 3^d ∣ Y+1 := by
    rw [show Y+1=y+1+2^(g+4)*(r+3^d*j) by unfold Y n;rw [pow_add];ring]
    exact hit j
  have py : 0<Y := by unfold Y;omega
  have pz : 0<Z := by unfold Z X;omega
  obtain ⟨u,pu,small,run⟩:=shrink pz py pay margin div
  rw [eq] at small
  refine ⟨u,pu,by omega,?_⟩
  rw [iterate_add_apply,run]
  exact (go (16*n)).trans eq

#print axioms budget
#print axioms shrink
#print axioms phase
end CollatzConjecture.SparseDigitCost
