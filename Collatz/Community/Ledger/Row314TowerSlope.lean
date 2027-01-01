import Collatz.Community.Ledger.SparseLinearGate
import Collatz.Community.Ledger.ForwardFreeHalving
import Collatz.Community.Ledger.OneFamilyCofinalRetainedSource

namespace CollatzConjecture.Row314TowerSlope
open Function
open SparseLinearPath (SafePath length)
open SparseReverseBlocks (tower buyer)
open SparseBalancedGate (X)
open ForwardFreeHalving (iterate_pow_two)

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

variable {p q a w u z i n x J v k : ℕ}

/-- A run of p odd steps is nondecreasing relative to its start. -/
theorem up (pos : 0<u) (le : n≤p) :
    2^p*u-1 ≤ shortcutStep^[n] (2^p*u-1) := by
  let r := 2^(p-n)*u
  have rp : 0<r := by unfold r; positivity
  have form : 2^p*u=2^n*r := by
    unfold r
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le le]
  rw [form,iterate_pow_two _ _ rp]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right r (Nat.pow_le_pow_left (by decide) n)) _

theorem down (x i : ℕ) : x ≤ 2^i*shortcutStep^[i] x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,mul_assoc,iterate_succ_apply']
    apply ih.trans
    apply Nat.mul_le_mul_left
    rw [shortcutStep]
    split <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega

theorem early (pu : 0<u) (pv : 0<v) (form : 2^p*u=z+1)
    (crest : 3^p*u-1=128*(2^J*v-1)) (le : n≤J+7+p) :
    z ≤ 128*shortcutStep^[n] z := by
  have eq : z=2^p*u-1 := by omega
  by_cases l : n≤p
  · rw [eq]
    exact (up pu l).trans (Nat.le_mul_of_pos_left _ (by decide))
  have ge : z≤128*(2^J*v-1) := by
    rw [←crest,eq]
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide) p)) _
  rw [show n=n-p+p by omega,iterate_add_apply,eq,iterate_pow_two p _ pu,crest]
  by_cases m : n-p≤7
  · have h := down (128*(2^J*v-1)) (n-p)
    have cap : 2^(n-p)≤128 := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) m
    exact (show 2^p*u-1≤128*(2^J*v-1) by omega).trans
      (h.trans (Nat.mul_le_mul_right _ cap))
  rw [show n-p=n-p-7+7 by omega,iterate_add_apply,
    show 128*(2^J*v-1)=2^7*(2^J*v-1) by rfl,Row314HeavyEscape.halve]
  exact (show 2^p*u-1≤128*(2^J*v-1) by omega).trans
    (Nat.mul_le_mul_left _ (up pv (by omega)))

theorem late (pu : 0<u) (pv : 0<v) (form : 2^p*u=z+1)
    (crest : 3^p*u-1=128*(2^J*v-1)) (le : J+7+p≤n) :
    3^J*z ≤ 2^n*shortcutStep^[n] z := by
  have eq : z=2^p*u-1 := by omega
  have ge : z≤128*(2^J*v-1) := by
    rw [←crest,eq]
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide) p)) _
  have step : shortcutStep^[J+7+p] z=3^J*v-1 := by
    rw [iterate_add_apply,eq,iterate_pow_two p _ pu,crest,iterate_add_apply,
        show 128*(2^J*v-1)=2^7*(2^J*v-1) by rfl,Row314HeavyEscape.halve,
        iterate_pow_two J _ pv]
  have cross : 3^J*(2^J*v-1)≤2^J*(3^J*v-1) := by
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,mul_left_comm (3^J) (2^J)]
    have := Nat.pow_le_pow_left (by decide : 2≤3) J
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  calc
    _ ≤ 3^J*(128*(2^J*v-1)) := Nat.mul_le_mul_left _ ge
    _ ≤ 128*(2^J*(3^J*v-1)) := by
      rw [mul_left_comm (3^J)]
      exact Nat.mul_le_mul_left _ cross
    _ = 2^(J+7)*(3^J*v-1) := by rw [pow_add]; ring
    _ ≤ 2^(J+7+p)*(3^J*v-1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ 2^(J+7+p)*(2^j*shortcutStep^[j] (3^J*v-1)) :=
      Nat.mul_le_mul_left _ (down _ _)
    _ = _ := by
      rw [←mul_assoc,←pow_add,show shortcutStep^[J+7+p+j] z=shortcutStep^[j] (3^J*v-1) by
        rw [add_comm (J+7+p),iterate_add_apply,step]]

theorem escape (pu : 0<u) (pv : 0<v) (form : 2^p*u=z+1)
    (crest : 3^p*u-1=128*(2^J*v-1)) (small : i<J) (xp : 2≤x)
    (path : SafePath x z (length i) i) : False := by
  have cmp : 2^(length i)*x ≤ 2*(3^i*z) := by
    calc
      _ ≤ 2^(length i)*(2*(x-1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*(2^(length i)*(x-1)) := by ring
      _ ≤ 2*(3^i*(z-1)) := Nat.mul_le_mul_left _ path.low
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  rcases le_total (length i) (J+7+p) with e|l
  · have b := early pu pv form crest e
    rw [path.hit] at b
    have gap : 256*3^i < (2:ℕ)^(length i) := by
      unfold length
      rw [pow_add,pow_mul,mul_comm ((2^5)^i)]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 256
        (Nat.pow_le_pow_left (by decide : 3≤(2:ℕ)^5) i))
        (Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by positivity))
    have big := Nat.mul_lt_mul_of_pos_right gap (show 0<x by omega)
    have comp := Nat.mul_le_mul_left (3^i) b
    rw [mul_left_comm (3^i) 128] at comp
    rw [mul_assoc] at big
    omega
  have bound := late pu pv form crest l
  rw [path.hit] at bound
  have low : 3*3^i≤(3:ℕ)^J := by
    rw [mul_comm,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) small
  have ll := Nat.mul_le_mul_right z low
  rw [mul_assoc] at ll
  have pos : 0<2^(length i)*x := by positivity
  omega

theorem budget (h : SparseLinearClock.Clock i q) : 3*i+46≤q := by
  have f := h.left.trans (Nat.pow_le_pow_left (show 3≤(2:ℕ)^2 by decide) _)
  rw [←pow_mul] at f
  by_contra no
  exact (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ))
    (show 2*(i+q)<length i+q by unfold length; omega)).not_ge f

theorem binary_bound (odd : w%2=1) (eq : 2^q*u=2^a*w) : q≤a := by
  by_contra! no
  have div : 2^(a+1)∣2^a*w := by
    rw [←eq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 no) _
  obtain ⟨m,h⟩ := div
  rw [pow_succ,mul_assoc] at h
  have r : w=2*m := Nat.eq_of_mul_eq_mul_left (by positivity) h
  omega

theorem binary (odd : w%2=1) (eq : 2^q*u=2^a*w) :
    ∃ p, a=q+p ∧ u=2^p*w := by
  obtain ⟨p,e⟩ := Nat.exists_eq_add_of_le (binary_bound odd eq)
  rw [e,pow_add,mul_assoc] at eq
  exact ⟨p,e,Nat.eq_of_mul_eq_mul_left (by positivity) eq⟩

theorem exact_power (odd : w%2=1) (par : u%2=1) (eq : 2^q*u=2^a*w) :
    q=a ∧ u=w := by
  have l:=binary_bound odd eq
  have r:=binary_bound par eq.symm
  have same : q=a := by omega
  rw [same] at eq
  exact ⟨same,Nat.eq_of_mul_eq_mul_left (by positivity) eq⟩

theorem factor_odd {x y : ℕ} (h : (x*y)%2=1) : y%2=1 := by
  rw [Nat.mul_mod] at h
  by_contra no
  rw [show y%2=0 by omega] at h
  simp at h

theorem high (h : 77≤q) (b : SparseBalancedGate.Balance p q) : 8≤p := by
  by_contra no
  have big : 512*2^q≤(3:ℕ)^q := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,pow_add,←mul_assoc]
    exact Nat.mul_le_mul (by decide +kernel) (Nat.pow_le_pow_left (by decide) _)
  have small : 2^p≤128 := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show p≤7 by omega)
  have top := b.2
  rw [pow_add] at top
  have := Nat.mul_le_mul_right (2^q) small
  have pos : 0<(2:ℕ)^q := by positivity
  omega

/-- If the crest has valuation seven, a balanced address is impossible. -/
theorem unbalanced {m : ℕ} (odd : w%2=1) (addr : tower k=2^(a+3)*w)
    (r : (3^a*w)%256=187) (h : SparseBalancedGate.Link m p q u k) : False := by
  have ge := high h.high h.cash
  have d : 256 ∣ 2^p*X m := dvd_mul_of_dvd_left
    (show 2^8 ∣ 2^p from pow_dvd_pow 2 ge) _
  obtain ⟨l,eq⟩ := d
  have t := h.tern
  rw [eq] at t
  have pu : u%2=1 := factor_odd (x:=3^(q+2)) (by rw [t]; omega)
  obtain ⟨same,ue⟩ := exact_power odd pu (h.bin.trans addr)
  rw [ue,same,show a+3+2=a+5 by omega,pow_add,show (3:ℕ)^5=243 by decide,
    mul_comm (3^a) 243,mul_assoc] at t
  omega

theorem unmixed {m : ℕ} (odd : w%2=1) (addr : tower k=2^(a+3)*w)
    (r : (3^a*w)%4=3) (h : SparseMixedGate.Link m q u k) : False := by
  have t := h.tern
  have pu : u%2=1 := factor_odd (x:=3^q) (by rw [t]; omega)
  obtain ⟨same,ue⟩ := exact_power odd pu (h.bin.trans addr)
  rw [ue,same,pow_add,show (3:ℕ)^3=27 by decide,mul_comm (3^a) 27,mul_assoc] at t
  omega

/-- A long second odd run cannot be the starting point of any path
appearing in the linear gate, including the case of an even cofactor. -/
theorem nonlinear {m : ℕ} (odd : w%2=1) (addr : tower k=2^(a+3)*w)
    (pv : 0<v) (crest : 243*(3^a*w)-1=128*(2^J*v-1)) (len : a/3<J)
    (h : SparseLinearGate.Link m i q z u k) : False := by
  obtain ⟨p,ep,eu⟩ := binary odd (h.bin.trans addr)
  have bound := budget h.timer
  have is : i<J := by omega
  have pu : 0<3^(q+2)*w := by
    have pos : 0<w := by omega
    positivity
  have y : 2^p*(3^(q+2)*w)=z+1 := by
    rw [←h.tern,eu]
    ring
  have f : 3^p*(3^(q+2)*w)-1=128*(2^J*v-1) := by
    rw [←mul_assoc,←pow_add,show p+(q+2)=5+a by omega,pow_add,mul_assoc]
    exact crest
  have xp : 2≤X m := by unfold X buyer; omega
  exact escape pu pv y f is xp h.core

#print axioms up
#print axioms down
#print axioms early
#print axioms late
#print axioms escape
#print axioms budget
#print axioms binary_bound
#print axioms exact_power
#print axioms high
#print axioms unbalanced
#print axioms unmixed
#print axioms nonlinear
end CollatzConjecture.Row314TowerSlope

namespace CollatzConjecture.Row314TallLive
open Row314TowerSlope (up down)
open ForwardFreeHalving (iterate_pow_two)
open OneFamilyRetainedSource (live)
open private survives from Collatz.Community.Ledger.OneFamilyCofinalRetainedSource

set_option maxRecDepth 60000
set_option maxHeartbeats 14000000

abbrev run (a : ℕ) := a/3+1

/-- The two congruences needed for the address and the long run are
coprime. This also keeps the cofactor below the liveness threshold. -/
theorem choose (a J : ℕ) (p : 0<J) :
    ∃ w v : ℕ, 0<w ∧ w<2^(J+15) ∧ 0<v ∧ (2^a*w)%243=154 ∧
      (3^a*w)%256=187 ∧ 243*(3^a*w)-1=128*(2^J*v-1) := by
  let D:=2^(J+7)
  have d : 256∣D := by
    exact pow_dvd_pow 2 (show 8≤J+7 by omega)
  have dp : 0<D := by unfold D; positivity
  have big : 256≤D := Nat.le_of_dvd dp d
  have cop : Nat.Coprime (3^(a+5)) D := ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  obtain ⟨s,_,hs⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop (by omega)
  have inv : 3^(a+5)*s ≡ 1 [MOD D] := by
    unfold Nat.ModEq
    rw [hs,Nat.mod_eq_of_lt (show 1<D by omega)]
  have rel : Nat.Coprime 243 D := (show Nat.Coprime 243 2 by decide).pow_right _
  let A:=154*122^a
  let B:=s*(D-127)
  let c:=Nat.chineseRemainder rel A B
  let w:=c.val
  have bound : w<243*D := Nat.chineseRemainder_lt_mul rel A B (by decide) dp.ne'
  have limit : w<2^(J+15) := by
    rw [show J+15=8+(J+7) by omega,pow_add]
    change w<256*D
    omega
  have ter : w ≡ A [MOD 243] := c.property.1
  have bin : w ≡ B [MOD D] := c.property.2
  have e : (2^a*w)%243=154 := by
    have h := (show 2*122 ≡ 1 [MOD 243] by decide).pow a
    rw [mul_pow,one_pow] at h
    have m : 2^a*A ≡ 154 [MOD 243] := by
      rw [show 2^a*A=154*(2^a*122^a) by unfold A; ring]
      simpa only [mul_one] using h.mul_left 154
    exact (ter.mul_left (2^a)).trans m
  have pos : 0<w := by
    by_contra! no
    rw [show w=0 by omega] at e
    simp at e
  have s0:=bin.mul_left (3^(a+5))
  unfold B at s0
  rw [←mul_assoc] at s0
  have s1:=(s0.trans (inv.mul_right (D-127))).add_right 127
  rw [one_mul,show D-127+127=D by omega,pow_add,show (3:ℕ)^5=243 by decide,
    mul_comm (3^a) 243,mul_assoc] at s1
  have hit : D∣243*(3^a*w)+127 := (s1.dvd_iff (dvd_refl D)).mpr (dvd_refl D)
  have mod : 256∣243*(3^a*w)+127 := d.trans hit
  obtain ⟨v,eq⟩ := hit
  have pv : 0<v := by
    by_contra! no
    rw [show v=0 by omega,mul_zero] at eq
    omega
  refine ⟨w,v,pos,limit,pv,e,by omega,?_⟩
  unfold D at eq
  rw [pow_add,mul_comm (2^J) (2^7),mul_assoc] at eq
  omega

theorem slack (h : ℕ) (hh : 75≤h) :
    2^(h+(h/3+16)) ≤ (3:ℕ)^h := by
  let i:=h/3-25
  let j:=h%3
  have eq : h=75+3*i+j := by dsimp [i,j]; omega
  rw [show h+(h/3+16)=116+4*i+j by dsimp [i,j]; omega,
    show (3:ℕ)^h=3^(75+3*i+j) by rw [←eq],
    pow_add 2, pow_add 3, pow_add 2, pow_add 3, pow_mul, pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by decide +kernel)
    (Nat.pow_le_pow_left (by decide) _)) (Nat.pow_le_pow_left (by decide) _)

theorem sustained {h w L : ℕ} (pos : 0<w) (bound : w<2^L)
    (room : 2^(h+L)≤(3:ℕ)^h) : live (2^h*w-1) := by
  have lim : Nat.size (2^h*w-1) ≤ h+L := by
    apply Nat.size_le.mpr
    rw [pow_add]
    have ls := Nat.mul_lt_mul_of_pos_left bound (by positivity : 0<(2:ℕ)^h)
    omega
  apply survives
  intro i le
  by_cases early : i≤h
  · exact up pos early
  let j := i-h
  have js : j≤L := by unfold j; omega
  have eq : i=j+h := by unfold j; omega
  rw [eq,Function.iterate_add_apply,iterate_pow_two h w pos]
  have lower := Nat.mul_le_mul_right w room
  rw [pow_add,mul_comm (2^h) (2^L),mul_assoc] at lower
  have hi := down (3^h*w-1) j
  have cap := Nat.mul_le_mul_right (shortcutStep^[j] (3^h*w-1))
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) js)
  by_contra! less
  have bad := Nat.mul_le_mul_left (2^L) (show shortcutStep^[j] (3^h*w-1)+1≤2^h*w-1 from less)
  rw [Nat.mul_add,mul_one] at bad
  have two : 0<(2:ℕ)^L := by positivity
  have lt : 2^L*(2^h*w-1)<2^L*(2^h*w) :=
    Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by positivity) (by decide)) two
  omega

theorem witness (a : ℕ) (ha : 74≤a) :
    ∃ k w v, 243*k+17=8*(2^a*w) ∧ (3^a*w)%256=187 ∧ 0<w ∧ 0<v ∧
      243*(3^a*w)-1=128*(2^(run a)*v-1) ∧ live (2*(2^a*w)-1) := by
  obtain ⟨w,v,p,b,q,e,r,f⟩ := choose a (run a) (by unfold run; omega)
  refine ⟨8*((2^a*w)/243)+5,w,v,by omega,r,p,q,f,?_⟩
  rw [show 2*(2^a*w)=2^(a+1)*w by rw [pow_succ]; ring]
  apply sustained p b
  exact le_trans (Nat.pow_le_pow_right (by decide) (by unfold run; omega))
    (slack (a+1) (by omega))

#print axioms choose
#print axioms slack
#print axioms sustained
#print axioms witness
end CollatzConjecture.Row314TallLive
